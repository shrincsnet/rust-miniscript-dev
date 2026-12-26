// SPDX-License-Identifier: CC0-1.0

//! Pay-to-Merkle-Root (P2MR) descriptors with SHRINCS, P-521 and secp256k1 keys.
//!
//! A P2MR output ([BIP 360]) is a witness program of version 2 whose 32 bytes are the Merkle root
//! of a script tree. It has no internal key and no key path. This module implements the output
//! type as the prototype node of <https://github.com/shrincsnet/bitcoin-dev> (branch
//! `26-12-08-p2mr-shrincs-p521`, `doc/p2mr-pqc.md`) defines it, after the design of "Design
//! for a Bitcoin cryptography upgrade" (Delving Bitcoin, December 2026). secp256k1 appears only as
//! a part of a hybrid key, never on its own.
//!
//! A leaf has one of two leaf versions:
//!
//! * the **PQC leaf version `0xc2`**, whose public keys start with a type byte: `0x01` for a
//!   48-byte [SHRINCS] key, `0x03` for a hybrid of a SHRINCS key and a 66-byte P-521 key, and
//!   `0x07` for a hybrid of a SHRINCS key, a P-521 key and a 32-byte x-only secp256k1 key. A
//!   hybrid key takes a signature of each of its parts;
//! * the **ECC leaf version `0xc4`**, whose public keys are told apart by their size: a 66-byte
//!   x-only P-521 key, signed for with a BIP 340 style Schnorr signature, or a 98-byte hybrid of a
//!   P-521 key and an x-only secp256k1 key, which takes a signature of each.
//!
//! Public keys put their strongest part first, signatures their weakest part first:
//!
//! | Key | Leaf version | Public key in script | Signature |
//! |:--|:--|:--|:--|
//! | `shrincs(S)` | PQC | `01 S` (49 bytes) | `shrincs ht` |
//! | `hybrid(S,P)` | PQC | `03 S P` (115 bytes) | `p521(132) shrincs ht` |
//! | `hybrid(S,P,X)` | PQC | `07 S P X` (147 bytes) | `secp(64) p521(132) shrincs ht` |
//! | `p521(P)` | ECC | `P` (66 bytes) | `p521(132) [ht]` |
//! | `p521(P,X)` | ECC | `P X` (98 bytes) | `secp(64) p521(132) [ht]` |
//!
//! Each part of a hybrid signature signs the sighash followed by every signature byte before it:
//! the secp256k1 part signs the sighash, the P-521 part `sighash || secp_sig` (or the sighash
//! alone when there is no secp256k1 part), the SHRINCS part `sighash || [secp_sig ||] p521_sig`.
//! The `key_version` of the signature message is given by [`MrKey::key_version`].
//!
//! Neither is a miniscript context, so a leaf is one of two fixed templates, a [`MrLeaf`]:
//!
//! * `pk_mr(KEY)`: `<KEY> OP_CHECKSIG`;
//! * `multi_mr(k,KEY_1,...,KEY_n)`:
//!   `<KEY_1> OP_CHECKSIG <KEY_2> OP_CHECKSIGADD ... <KEY_n> OP_CHECKSIGADD <k> OP_NUMEQUAL`,
//!
//! where each `KEY` is `shrincs(HEX)`, `hybrid(SHRINCS_HEX,P521_HEX)`,
//! `hybrid(SHRINCS_HEX,P521_HEX,SECP256K1_XONLY_HEX)`, `p521(HEX)` or
//! `p521(P521_HEX,SECP256K1_XONLY_HEX)`. The keys of a leaf decide its leaf version: `shrincs` and
//! `hybrid` keys make a PQC leaf, `p521` keys an ECC leaf, and the two kinds cannot be mixed in one
//! leaf.
//!
//! The descriptor is `mr(TREE)`, where `TREE` is a leaf or `{TREE,TREE}`:
//!
//! ```text
//! mr({pk_mr(shrincs(8f2a...)),pk_mr(p521(0044...))})
//! ```
//!
//! # What to know
//!
//! * **A tree of a single leaf is spendable by anyone** under the rules of BIP 360, so [`Mr`]
//!   requires two leaves or more. To make an output of one script, use the script twice.
//! * None of these keys can be derived from an extended public key, so an `mr()` descriptor has
//!   no wildcard: it describes exactly one script.
//! * This library does not sign or verify. A [`Satisfier`] supplies signatures through
//!   [`Satisfier::lookup_mr_sig`]; for a PSBT they are read from proprietary input fields, see
//!   [`PSBT_P2MR_PREFIX`].
//! * A signature of the PQC leaf version always ends in a sighash type byte, which is not `0x00`.
//! * The secp256k1 part of a key is checked to be a valid x-only key when it is parsed.
//!
//! # Experimental
//!
//! Only test networks that run the node above enforce any of this. Everywhere else a witness
//! program of version 2 is spendable by anyone.
//!
//! [BIP 360]: https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki
//! [SHRINCS]: https://github.com/SHRINCS/shrincs-bip

use core::convert::TryFrom;
use core::fmt;
use core::marker::PhantomData;
use core::str::FromStr;

use bitcoin::hashes::Hash as _;
use bitcoin::opcodes::all::{OP_CHECKSIG, OP_CHECKSIGADD, OP_NUMEQUAL};
use bitcoin::script::{self, Instruction, PushBytesBuf};
use bitcoin::secp256k1::XOnlyPublicKey;
use bitcoin::taproot::{LeafVersion, TapLeafHash, TapNodeHash};
use bitcoin::{Address, Network, Script, ScriptBuf, Weight, WitnessProgram, WitnessVersion};
use sync::Arc;

use super::checksum::{self, verify_checksum};
use super::mux::{ShrincsPk, SHRINCS_MAX_SIGNATURE_SIZE};
use crate::policy::semantic::Policy;
use crate::policy::Liftable;
use crate::prelude::*;
use crate::util::{varint_len, witness_size};
use crate::{
    expression, Error, ForEachKey, FromStrKey, MiniscriptKey, Satisfier, Threshold, ToPublicKey,
    TranslateErr, Translator,
};

/// The consensus value of the PQC leaf version of P2MR.
pub const P2MR_LEAF_PQC: u8 = 0xc2;
/// The consensus value of the ECC leaf version of P2MR.
pub const P2MR_LEAF_ECC: u8 = 0xc4;
/// The type byte of a SHRINCS public key in the PQC leaf version.
pub const P2MR_KEY_TYPE_SHRINCS: u8 = 0x01;
/// The type byte of a hybrid SHRINCS and P-521 public key in the PQC leaf version.
pub const P2MR_KEY_TYPE_HYBRID: u8 = 0x03;
/// The type byte of a hybrid SHRINCS, P-521 and secp256k1 public key in the PQC leaf version.
pub const P2MR_KEY_TYPE_HYBRID_SECP256K1: u8 = 0x07;
/// The `key_version` of the signature message for a P-521 key in the ECC leaf version.
pub const P2MR_ECC_KEY_VERSION_P521: u8 = 0x00;
/// The `key_version` of the signature message for a hybrid P-521 and secp256k1 key in the ECC
/// leaf version.
pub const P2MR_ECC_KEY_VERSION_P521_SECP256K1: u8 = 0x06;
/// The byte size of an x-only secp256k1 public key.
pub const SECP256K1_PUBLIC_KEY_SIZE: usize = 32;
/// The byte size of a BIP 340 Schnorr signature over secp256k1, without a sighash type byte.
pub const SECP256K1_SIGNATURE_SIZE: usize = 64;
/// The byte size of a hybrid P-521 and secp256k1 public key of the ECC leaf version.
pub const P521_SECP256K1_PUBLIC_KEY_SIZE: usize = P521_PUBLIC_KEY_SIZE + SECP256K1_PUBLIC_KEY_SIZE;
/// The byte size of an x-only P-521 public key.
pub const P521_PUBLIC_KEY_SIZE: usize = 66;
/// The byte size of a P-521 Schnorr signature, without a sighash type byte.
pub const P521_SIGNATURE_SIZE: usize = 132;
/// The maximum stack element size in the PQC leaf version.
pub const P2MR_PQC_MAX_STACK_ELEMENT_SIZE: usize = 6000;
/// The maximum number of keys in a `multi_mr`.
pub const MR_MAX_KEYS: usize = 999;
/// The maximum depth of a leaf in the script tree.
pub const MR_MAX_DEPTH: usize = 128;
/// The PSBT proprietary key prefix of the P2MR input fields.
///
/// Two subtypes are defined:
///
/// * [`PSBT_P2MR_LEAF_SCRIPT_SUBTYPE`]: the key data is the control block of a leaf (one byte
///   `leaf_version | 1`, then the Merkle branch), the value is the leaf script. This is
///   `PSBT_IN_TAP_LEAF_SCRIPT` of BIP 371 for a control block without an internal key.
/// * [`PSBT_P2MR_SIG_SUBTYPE`]: the key data is the public key as the script pushes it, then the
///   32-byte leaf hash; the value is the signature as it goes in the witness.
pub const PSBT_P2MR_PREFIX: &[u8] = b"p2mr";
/// The PSBT proprietary subtype of a P2MR leaf script. See [`PSBT_P2MR_PREFIX`].
pub const PSBT_P2MR_LEAF_SCRIPT_SUBTYPE: u8 = 0x00;
/// The PSBT proprietary subtype of a P2MR signature. See [`PSBT_P2MR_PREFIX`].
pub const PSBT_P2MR_SIG_SUBTYPE: u8 = 0x01;

fn parse_hex<const N: usize>(s: &str) -> Option<[u8; N]> {
    let b = s.as_bytes();
    if b.len() != N * 2 {
        return None;
    }
    let nibble = |c: u8| match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        b'A'..=b'F' => Some(c - b'A' + 10),
        _ => None,
    };
    let mut out = [0u8; N];
    for (i, pair) in b.chunks(2).enumerate() {
        out[i] = (nibble(pair[0])? << 4) | nibble(pair[1])?;
    }
    Some(out)
}

/// A 66-byte x-only P-521 public key: the big-endian X coordinate of a point of the curve.
///
/// This crate treats the key as opaque bytes: it does not check that the point is on the curve.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct P521Pk([u8; P521_PUBLIC_KEY_SIZE]);

impl P521Pk {
    /// Wraps a serialized x-only P-521 public key.
    pub const fn from_bytes(bytes: [u8; P521_PUBLIC_KEY_SIZE]) -> Self { P521Pk(bytes) }

    /// Parses a key from a slice of exactly 66 bytes.
    pub fn from_slice(bytes: &[u8]) -> Option<Self> {
        <[u8; P521_PUBLIC_KEY_SIZE]>::try_from(bytes)
            .ok()
            .map(P521Pk)
    }

    /// The serialized public key.
    pub const fn to_bytes(self) -> [u8; P521_PUBLIC_KEY_SIZE] { self.0 }

    /// The serialized public key.
    pub const fn as_bytes(&self) -> &[u8; P521_PUBLIC_KEY_SIZE] { &self.0 }
}

impl fmt::Display for P521Pk {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for b in &self.0 {
            write!(f, "{:02x}", b)?;
        }
        Ok(())
    }
}

impl fmt::Debug for P521Pk {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { fmt::Display::fmt(self, f) }
}

impl FromStr for P521Pk {
    type Err = Error;

    fn from_str(s: &str) -> Result<Self, Error> {
        parse_hex(s)
            .map(P521Pk)
            .ok_or_else(|| Error::Unexpected(format!("invalid P-521 public key `{}`", s)))
    }
}

/// The leaf version of a P2MR leaf.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum MrLeafVersion {
    /// The PQC leaf version, `0xc2`: SHRINCS and hybrid keys.
    Pqc,
    /// The ECC leaf version, `0xc4`: P-521 keys and hybrid P-521 and secp256k1 keys.
    Ecc,
}

impl MrLeafVersion {
    /// The consensus value of the leaf version.
    pub fn to_consensus(self) -> u8 {
        match self {
            MrLeafVersion::Pqc => P2MR_LEAF_PQC,
            MrLeafVersion::Ecc => P2MR_LEAF_ECC,
        }
    }

    /// The leaf version with this consensus value, if it is one of the two.
    pub fn from_consensus(version: u8) -> Option<Self> {
        match version {
            P2MR_LEAF_PQC => Some(MrLeafVersion::Pqc),
            P2MR_LEAF_ECC => Some(MrLeafVersion::Ecc),
            _ => None,
        }
    }

    /// The leaf version as a [`LeafVersion`], for computing leaf hashes.
    pub fn to_leaf_version(self) -> LeafVersion {
        LeafVersion::from_consensus(self.to_consensus()).expect("valid future leaf versions")
    }

    /// The first byte of the control block of a leaf of this version.
    pub fn control_byte(self) -> u8 { self.to_consensus() | 1 }
}

/// A public key in a P2MR leaf.
///
/// A new kind of key may be added in a future version: match with a wildcard arm, or use the
/// accessors ([`MrKey::shrincs`], [`MrKey::p521`], [`MrKey::secp256k1`], [`MrKey::key_type`],
/// [`MrKey::key_version`]).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MrKey {
    /// A SHRINCS key, of the PQC leaf version: `0x01 || key` in script.
    Shrincs(ShrincsPk),
    /// A SHRINCS key and a P-521 key which both sign, of the PQC leaf version:
    /// `0x03 || SHRINCS key || P-521 key` in script.
    Hybrid(ShrincsPk, P521Pk),
    /// A SHRINCS key, a P-521 key and an x-only secp256k1 key which all sign, of the PQC leaf
    /// version: `0x07 || SHRINCS key || P-521 key || secp256k1 key` in script, 147 bytes.
    HybridSecp256k1(ShrincsPk, P521Pk, XOnlyPublicKey),
    /// A P-521 key, of the ECC leaf version: the 66 bytes of the key in script.
    P521(P521Pk),
    /// A P-521 key and an x-only secp256k1 key which both sign, of the ECC leaf version:
    /// `P-521 key || secp256k1 key` in script, 98 bytes.
    P521Secp256k1(P521Pk, XOnlyPublicKey),
}

impl MrKey {
    /// The leaf version this key belongs to.
    pub fn leaf_version(&self) -> MrLeafVersion {
        match self {
            MrKey::Shrincs(..) | MrKey::Hybrid(..) | MrKey::HybridSecp256k1(..) => {
                MrLeafVersion::Pqc
            }
            MrKey::P521(..) | MrKey::P521Secp256k1(..) => MrLeafVersion::Ecc,
        }
    }

    /// The type byte which starts the key in script, for a key of the PQC leaf version
    /// ([`P2MR_KEY_TYPE_SHRINCS`], [`P2MR_KEY_TYPE_HYBRID`] or
    /// [`P2MR_KEY_TYPE_HYBRID_SECP256K1`]). `None` for a key of the ECC leaf version, which has no
    /// type byte.
    pub fn key_type(&self) -> Option<u8> {
        match self {
            MrKey::Shrincs(..) => Some(P2MR_KEY_TYPE_SHRINCS),
            MrKey::Hybrid(..) => Some(P2MR_KEY_TYPE_HYBRID),
            MrKey::HybridSecp256k1(..) => Some(P2MR_KEY_TYPE_HYBRID_SECP256K1),
            MrKey::P521(..) | MrKey::P521Secp256k1(..) => None,
        }
    }

    /// The `key_version` of the signature message (the BIP 342 message extension) for this key:
    /// the key type byte in the PQC leaf version, [`P2MR_ECC_KEY_VERSION_P521`] (zero) for a
    /// P-521 key and [`P2MR_ECC_KEY_VERSION_P521_SECP256K1`] (`0x06`) for a hybrid P-521 and
    /// secp256k1 key in the ECC leaf version.
    pub fn key_version(&self) -> u8 {
        match self {
            MrKey::Shrincs(..) => P2MR_KEY_TYPE_SHRINCS,
            MrKey::Hybrid(..) => P2MR_KEY_TYPE_HYBRID,
            MrKey::HybridSecp256k1(..) => P2MR_KEY_TYPE_HYBRID_SECP256K1,
            MrKey::P521(..) => P2MR_ECC_KEY_VERSION_P521,
            MrKey::P521Secp256k1(..) => P2MR_ECC_KEY_VERSION_P521_SECP256K1,
        }
    }

    /// The SHRINCS key, if the key has one.
    pub fn shrincs(&self) -> Option<&ShrincsPk> {
        match self {
            MrKey::Shrincs(pk) | MrKey::Hybrid(pk, _) | MrKey::HybridSecp256k1(pk, _, _) => {
                Some(pk)
            }
            MrKey::P521(..) | MrKey::P521Secp256k1(..) => None,
        }
    }

    /// The P-521 key, if the key has one.
    pub fn p521(&self) -> Option<&P521Pk> {
        match self {
            MrKey::Hybrid(_, pk)
            | MrKey::HybridSecp256k1(_, pk, _)
            | MrKey::P521(pk)
            | MrKey::P521Secp256k1(pk, _) => Some(pk),
            MrKey::Shrincs(..) => None,
        }
    }

    /// The x-only secp256k1 key, if the key has one.
    pub fn secp256k1(&self) -> Option<&XOnlyPublicKey> {
        match self {
            MrKey::HybridSecp256k1(_, _, pk) | MrKey::P521Secp256k1(_, pk) => Some(pk),
            MrKey::Shrincs(..) | MrKey::Hybrid(..) | MrKey::P521(..) => None,
        }
    }

    /// The size of the key as pushed in script, excluding the push opcode.
    pub fn encoded_len(&self) -> usize {
        use super::mux::SHRINCS_PUBLIC_KEY_SIZE;
        match self {
            MrKey::Shrincs(..) => 1 + SHRINCS_PUBLIC_KEY_SIZE,
            MrKey::Hybrid(..) => 1 + SHRINCS_PUBLIC_KEY_SIZE + P521_PUBLIC_KEY_SIZE,
            MrKey::HybridSecp256k1(..) => {
                1 + SHRINCS_PUBLIC_KEY_SIZE + P521_PUBLIC_KEY_SIZE + SECP256K1_PUBLIC_KEY_SIZE
            }
            MrKey::P521(..) => P521_PUBLIC_KEY_SIZE,
            MrKey::P521Secp256k1(..) => P521_SECP256K1_PUBLIC_KEY_SIZE,
        }
    }

    /// The key bytes as pushed in script.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.encoded_len());
        match self {
            MrKey::Shrincs(pk) => {
                out.push(P2MR_KEY_TYPE_SHRINCS);
                out.extend_from_slice(pk.as_bytes());
            }
            MrKey::Hybrid(shrincs, p521) => {
                out.push(P2MR_KEY_TYPE_HYBRID);
                out.extend_from_slice(shrincs.as_bytes());
                out.extend_from_slice(p521.as_bytes());
            }
            MrKey::HybridSecp256k1(shrincs, p521, secp) => {
                out.push(P2MR_KEY_TYPE_HYBRID_SECP256K1);
                out.extend_from_slice(shrincs.as_bytes());
                out.extend_from_slice(p521.as_bytes());
                out.extend_from_slice(&secp.serialize());
            }
            MrKey::P521(pk) => out.extend_from_slice(pk.as_bytes()),
            MrKey::P521Secp256k1(p521, secp) => {
                out.extend_from_slice(p521.as_bytes());
                out.extend_from_slice(&secp.serialize());
            }
        }
        out
    }

    /// Parses a key as pushed in a script of the leaf version `version`. Returns `None` for
    /// unknown key types, for keys of the wrong size and for keys whose secp256k1 part is not a
    /// valid x-only key.
    pub fn from_bytes(bytes: &[u8], version: MrLeafVersion) -> Option<Self> {
        use super::mux::SHRINCS_PUBLIC_KEY_SIZE;
        match version {
            MrLeafVersion::Ecc => match bytes.len() {
                P521_PUBLIC_KEY_SIZE => P521Pk::from_slice(bytes).map(MrKey::P521),
                P521_SECP256K1_PUBLIC_KEY_SIZE => {
                    let (p521, secp) = bytes.split_at(P521_PUBLIC_KEY_SIZE);
                    Some(MrKey::P521Secp256k1(
                        P521Pk::from_slice(p521)?,
                        XOnlyPublicKey::from_slice(secp).ok()?,
                    ))
                }
                _ => None,
            },
            MrLeafVersion::Pqc => {
                let (ty, data) = bytes.split_first()?;
                match *ty {
                    P2MR_KEY_TYPE_SHRINCS => ShrincsPk::from_slice(data).map(MrKey::Shrincs),
                    P2MR_KEY_TYPE_HYBRID
                        if data.len() == SHRINCS_PUBLIC_KEY_SIZE + P521_PUBLIC_KEY_SIZE =>
                    {
                        let (shrincs, p521) = data.split_at(SHRINCS_PUBLIC_KEY_SIZE);
                        Some(MrKey::Hybrid(
                            ShrincsPk::from_slice(shrincs)?,
                            P521Pk::from_slice(p521)?,
                        ))
                    }
                    P2MR_KEY_TYPE_HYBRID_SECP256K1
                        if data.len()
                            == SHRINCS_PUBLIC_KEY_SIZE
                                + P521_PUBLIC_KEY_SIZE
                                + SECP256K1_PUBLIC_KEY_SIZE =>
                    {
                        let (shrincs, rest) = data.split_at(SHRINCS_PUBLIC_KEY_SIZE);
                        let (p521, secp) = rest.split_at(P521_PUBLIC_KEY_SIZE);
                        Some(MrKey::HybridSecp256k1(
                            ShrincsPk::from_slice(shrincs)?,
                            P521Pk::from_slice(p521)?,
                            XOnlyPublicKey::from_slice(secp).ok()?,
                        ))
                    }
                    _ => None,
                }
            }
        }
    }

    /// The maximum size of a signature by this key as it goes in the witness, without its length
    /// prefix, assuming SHRINCS signatures are at most `shrincs_sig_size` bytes **without** their
    /// sighash type byte.
    ///
    /// A signature of the ECC leaf version is counted with its optional sighash type byte.
    pub fn max_sig_size(&self, shrincs_sig_size: usize) -> usize {
        match self {
            MrKey::Shrincs(..) => shrincs_sig_size + 1,
            MrKey::Hybrid(..) => P521_SIGNATURE_SIZE + shrincs_sig_size + 1,
            MrKey::HybridSecp256k1(..) => {
                SECP256K1_SIGNATURE_SIZE + P521_SIGNATURE_SIZE + shrincs_sig_size + 1
            }
            MrKey::P521(..) => P521_SIGNATURE_SIZE + 1,
            MrKey::P521Secp256k1(..) => SECP256K1_SIGNATURE_SIZE + P521_SIGNATURE_SIZE + 1,
        }
    }

    /// The PSBT proprietary key under which a signature by this key for `leaf_hash` is stored.
    pub fn psbt_sig_key(&self, leaf_hash: &TapLeafHash) -> bitcoin::psbt::raw::ProprietaryKey {
        let mut key = self.to_bytes();
        key.extend_from_slice(leaf_hash.as_byte_array());
        bitcoin::psbt::raw::ProprietaryKey {
            prefix: PSBT_P2MR_PREFIX.to_vec(),
            subtype: PSBT_P2MR_SIG_SUBTYPE,
            key,
        }
    }

    fn from_tree(tree: &expression::Tree) -> Result<Self, Error> {
        match (tree.name, tree.args.len()) {
            ("shrincs", 1) => {
                expression::terminal(&tree.args[0], ShrincsPk::from_str).map(MrKey::Shrincs)
            }
            ("hybrid", 2) => Ok(MrKey::Hybrid(
                expression::terminal(&tree.args[0], ShrincsPk::from_str)?,
                expression::terminal(&tree.args[1], P521Pk::from_str)?,
            )),
            ("hybrid", 3) => Ok(MrKey::HybridSecp256k1(
                expression::terminal(&tree.args[0], ShrincsPk::from_str)?,
                expression::terminal(&tree.args[1], P521Pk::from_str)?,
                expression::terminal(&tree.args[2], parse_secp256k1)?,
            )),
            ("p521", 1) => expression::terminal(&tree.args[0], P521Pk::from_str).map(MrKey::P521),
            ("p521", 2) => Ok(MrKey::P521Secp256k1(
                expression::terminal(&tree.args[0], P521Pk::from_str)?,
                expression::terminal(&tree.args[1], parse_secp256k1)?,
            )),
            _ => Err(Error::Unexpected(format!(
                "{}[#{} args] while parsing a P2MR key: expected shrincs(KEY), \
                 hybrid(SHRINCS_KEY,P521_KEY), hybrid(SHRINCS_KEY,P521_KEY,SECP256K1_KEY), \
                 p521(KEY) or p521(P521_KEY,SECP256K1_KEY)",
                tree.name,
                tree.args.len()
            ))),
        }
    }
}

// Parses 64 hex characters of an x-only secp256k1 key, which must be a valid point.
fn parse_secp256k1(s: &str) -> Result<XOnlyPublicKey, Error> {
    parse_hex::<SECP256K1_PUBLIC_KEY_SIZE>(s)
        .and_then(|bytes| XOnlyPublicKey::from_slice(&bytes).ok())
        .ok_or_else(|| Error::Unexpected(format!("invalid x-only secp256k1 public key `{}`", s)))
}

impl fmt::Display for MrKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MrKey::Shrincs(pk) => write!(f, "shrincs({})", pk),
            MrKey::Hybrid(shrincs, p521) => write!(f, "hybrid({},{})", shrincs, p521),
            MrKey::HybridSecp256k1(shrincs, p521, secp) => {
                write!(f, "hybrid({},{},{})", shrincs, p521, secp)
            }
            MrKey::P521(pk) => write!(f, "p521({})", pk),
            MrKey::P521Secp256k1(p521, secp) => write!(f, "p521({},{})", p521, secp),
        }
    }
}

impl fmt::Debug for MrKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { fmt::Display::fmt(self, f) }
}

/// A P2MR leaf: a single key or a `k`-of-`n` threshold over keys of one leaf version. See the
/// [module documentation](self).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MrLeaf {
    /// `None` for `pk_mr`, the threshold for `multi_mr`.
    k: Option<usize>,
    keys: Vec<MrKey>,
}

impl MrLeaf {
    /// A `pk_mr(KEY)` leaf: `<KEY> OP_CHECKSIG`.
    pub fn single(key: MrKey) -> Self { MrLeaf { k: None, keys: vec![key] } }

    /// A `multi_mr(k,KEY_1,...,KEY_n)` leaf.
    ///
    /// Errors unless `1 <= k <= n <= MR_MAX_KEYS`, all keys are distinct and all keys are of the
    /// same leaf version.
    pub fn multi(k: usize, keys: Vec<MrKey>) -> Result<Self, Error> {
        if k == 0 || k > keys.len() || keys.len() > MR_MAX_KEYS {
            return Err(Error::Unexpected(format!(
                "invalid multi_mr threshold {} of {}",
                k,
                keys.len()
            )));
        }
        for (i, key) in keys.iter().enumerate() {
            if keys[..i].contains(key) {
                return Err(Error::Unexpected(format!("duplicate key {} in multi_mr", key)));
            }
            if key.leaf_version() != keys[0].leaf_version() {
                return Err(Error::Unexpected(
                    "multi_mr mixes keys of the PQC and ECC leaf versions".to_string(),
                ));
            }
        }
        Ok(MrLeaf { k: Some(k), keys })
    }

    /// The number of signatures required.
    pub fn k(&self) -> usize { self.k.unwrap_or(1) }

    /// The keys, in script order.
    pub fn keys(&self) -> &[MrKey] { &self.keys }

    /// Whether this is a `pk_mr` leaf, as opposed to a `multi_mr` leaf.
    pub fn is_single(&self) -> bool { self.k.is_none() }

    /// The leaf version of this leaf.
    pub fn leaf_version(&self) -> MrLeafVersion { self.keys[0].leaf_version() }

    /// The size in bytes of the leaf script.
    pub fn script_size(&self) -> usize {
        let keys: usize = self
            .keys
            .iter()
            .map(|key| {
                let len = key.encoded_len();
                // Keys of 76 bytes or more are pushed with OP_PUSHDATA1.
                let push = if len < 76 { 1 } else { 2 };
                push + len + 1
            })
            .sum();
        match self.k {
            None => keys,
            Some(k) => keys + script::Builder::new().push_int(k as i64).len() + 1,
        }
    }

    /// The number of witness stack elements consumed by the script: one per key.
    pub fn max_satisfaction_witness_elements(&self) -> usize { self.keys.len() }

    /// The maximum size in bytes of the witness items satisfying the script, including their
    /// length prefixes, assuming SHRINCS signatures are at most `shrincs_sig_size` bytes without
    /// their sighash type byte.
    pub fn max_satisfaction_size(&self, shrincs_sig_size: usize) -> usize {
        let mut sizes: Vec<usize> = self
            .keys
            .iter()
            .map(|key| {
                let size = key.max_sig_size(shrincs_sig_size);
                varint_len(size) + size
            })
            .collect();
        sizes.sort_unstable_by(|a, b| b.cmp(a));
        let k = self.k();
        // Keys which do not sign take an empty witness item, which is one byte.
        sizes[..k].iter().sum::<usize>() + (sizes.len() - k)
    }

    /// Encodes the leaf script.
    pub fn encode(&self) -> ScriptBuf {
        let mut builder = script::Builder::new();
        for (i, key) in self.keys.iter().enumerate() {
            let push = PushBytesBuf::try_from(key.to_bytes()).expect("keys are short");
            builder = builder.push_slice(push).push_opcode(if i == 0 {
                OP_CHECKSIG
            } else {
                OP_CHECKSIGADD
            });
        }
        if let Some(k) = self.k {
            builder = builder.push_int(k as i64).push_opcode(OP_NUMEQUAL);
        }
        builder.into_script()
    }

    /// The leaf hash of the script under its leaf version.
    pub fn leaf_hash(&self) -> TapLeafHash {
        TapLeafHash::from_script(&self.encode(), self.leaf_version().to_leaf_version())
    }

    /// Builds the witness stack items which satisfy the script (excluding the script and control
    /// block), using the signatures `satisfier` has for the leaf. If more than `k` signatures are
    /// available the smallest ones are used. Returns `None` if fewer than `k` are available.
    pub fn satisfy<Pk, S>(&self, satisfier: &S) -> Option<Vec<Vec<u8>>>
    where
        Pk: MiniscriptKey + ToPublicKey,
        S: Satisfier<Pk>,
    {
        let leaf_hash = self.leaf_hash();
        let mut sigs: Vec<Option<Vec<u8>>> = self
            .keys
            .iter()
            .map(|key| satisfier.lookup_mr_sig(key, &leaf_hash))
            .collect();

        // Keep the `k` smallest signatures; an empty item means "this key does not sign", so an
        // empty signature from the satisfier is not counted as one.
        let mut available: Vec<(usize, usize)> = sigs
            .iter()
            .enumerate()
            .filter_map(|(i, sig)| {
                sig.as_ref()
                    .filter(|sig| !sig.is_empty())
                    .map(|sig| (sig.len(), i))
            })
            .collect();
        if available.len() < MrLeaf::k(self) {
            return None;
        }
        available.sort_unstable();
        for (_, i) in available.drain(MrLeaf::k(self)..) {
            sigs[i] = None;
        }
        // The signature for the first key is consumed first, so it is the top of the stack.
        Some(
            sigs.into_iter()
                .rev()
                .map(Option::unwrap_or_default)
                .collect(),
        )
    }

    /// Parses a leaf script of the leaf version `version` which follows one of the two templates.
    /// Returns `None` for any other script.
    pub fn parse_script(script: &Script, version: MrLeafVersion) -> Option<Self> {
        let mut instructions = script.instructions_minimal();
        let mut keys = Vec::new();
        loop {
            let key = match instructions.next()?.ok()? {
                Instruction::PushBytes(bytes) if !keys.is_empty() => {
                    match MrKey::from_bytes(bytes.as_bytes(), version) {
                        Some(key) => key,
                        // Not a key: this must be the threshold.
                        None => {
                            let k = script::read_scriptint(bytes.as_bytes()).ok()?;
                            return Self::parse_tail(k, keys, instructions);
                        }
                    }
                }
                Instruction::PushBytes(bytes) => MrKey::from_bytes(bytes.as_bytes(), version)?,
                Instruction::Op(op) if !keys.is_empty() => {
                    let k = Instruction::Op(op).script_num()?;
                    return Self::parse_tail(k, keys, instructions);
                }
                Instruction::Op(..) => return None,
            };
            let expected = if keys.is_empty() {
                OP_CHECKSIG
            } else {
                OP_CHECKSIGADD
            };
            if instructions.next()?.ok()?.opcode()? != expected {
                return None;
            }
            keys.push(key);
            if instructions.as_script().is_empty() {
                // `<KEY> OP_CHECKSIG` only: a pk_mr leaf.
                return if keys.len() == 1 {
                    Some(Self::single(keys.remove(0)))
                } else {
                    None
                };
            }
        }
    }

    fn parse_tail(
        k: i64,
        keys: Vec<MrKey>,
        mut instructions: script::Instructions<'_>,
    ) -> Option<Self> {
        if instructions.next()?.ok()?.opcode()? != OP_NUMEQUAL || instructions.next().is_some() {
            return None;
        }
        let k = usize::try_from(k).ok()?;
        Self::multi(k, keys).ok()
    }

    fn from_tree(top: &expression::Tree) -> Result<Self, Error> {
        match (top.name, top.args.len()) {
            ("pk_mr", 1) => Ok(Self::single(MrKey::from_tree(&top.args[0])?)),
            ("multi_mr", n) if n >= 2 => {
                let k = expression::terminal(&top.args[0], expression::parse_num)? as usize;
                let keys = top.args[1..]
                    .iter()
                    .map(MrKey::from_tree)
                    .collect::<Result<Vec<_>, _>>()?;
                Self::multi(k, keys)
            }
            _ => Err(Error::Unexpected(format!(
                "{}[#{} args] while parsing a P2MR leaf: expected pk_mr(KEY) or multi_mr(k,KEY,...)",
                top.name,
                top.args.len()
            ))),
        }
    }
}

impl FromStr for MrLeaf {
    type Err = Error;

    fn from_str(s: &str) -> Result<Self, Error> {
        expression::check_valid_chars(s)?;
        let tree = expression::Tree::from_str(s)?;
        Self::from_tree(&tree)
    }
}

impl fmt::Display for MrLeaf {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.k {
            None => write!(f, "pk_mr({})", self.keys[0]),
            Some(k) => {
                write!(f, "multi_mr({}", k)?;
                for key in &self.keys {
                    write!(f, ",{}", key)?;
                }
                f.write_str(")")
            }
        }
    }
}

impl fmt::Debug for MrLeaf {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { fmt::Display::fmt(self, f) }
}

/// The script tree of a P2MR output.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MrTree {
    /// A leaf.
    Leaf(Arc<MrLeaf>),
    /// Two subtrees.
    Branch(Arc<MrTree>, Arc<MrTree>),
}

impl MrTree {
    /// A tree of one leaf.
    pub fn leaf(leaf: MrLeaf) -> Self { MrTree::Leaf(Arc::new(leaf)) }

    /// A tree of two subtrees.
    pub fn combine(left: MrTree, right: MrTree) -> Self {
        MrTree::Branch(Arc::new(left), Arc::new(right))
    }

    /// The depth of the deepest leaf: zero for a tree of a single leaf.
    pub fn height(&self) -> usize {
        match self {
            MrTree::Leaf(..) => 0,
            MrTree::Branch(left, right) => 1 + core::cmp::max(left.height(), right.height()),
        }
    }

    // The hash of the node, and every leaf below it with its Merkle branch up to the node.
    fn walk<'a>(&'a self, leaves: &mut Vec<(&'a MrLeaf, Vec<TapNodeHash>)>) -> TapNodeHash {
        match self {
            MrTree::Leaf(leaf) => {
                leaves.push((leaf, Vec::new()));
                TapNodeHash::from(leaf.leaf_hash())
            }
            MrTree::Branch(left, right) => {
                let start = leaves.len();
                let left_hash = left.walk(leaves);
                let mid = leaves.len();
                let right_hash = right.walk(leaves);
                for (_, branch) in &mut leaves[start..mid] {
                    branch.push(right_hash);
                }
                for (_, branch) in &mut leaves[mid..] {
                    branch.push(left_hash);
                }
                TapNodeHash::from_node_hashes(left_hash, right_hash)
            }
        }
    }

    fn from_tree(tree: &expression::Tree) -> Result<Self, Error> {
        match tree {
            expression::Tree { name, args } if !name.is_empty() && args.is_empty() => {
                Ok(MrTree::leaf(MrLeaf::from_str(name)?))
            }
            expression::Tree { name, args } if name.is_empty() && args.len() == 2 => {
                Ok(MrTree::combine(Self::from_tree(&args[0])?, Self::from_tree(&args[1])?))
            }
            _ => Err(Error::Unexpected(
                "unknown format for the script tree while parsing a P2MR descriptor".to_string(),
            )),
        }
    }
}

impl fmt::Display for MrTree {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MrTree::Leaf(leaf) => write!(f, "{}", leaf),
            MrTree::Branch(left, right) => write!(f, "{{{},{}}}", left, right),
        }
    }
}

impl fmt::Debug for MrTree {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { fmt::Display::fmt(self, f) }
}

/// Whether `script_pubkey` is a P2MR output: `OP_2 <32 bytes>`.
pub fn is_p2mr(script_pubkey: &Script) -> bool {
    let bytes = script_pubkey.as_bytes();
    bytes.len() == 34 && bytes[0] == 0x52 && bytes[1] == 0x20
}

/// Checks that a serialized control block proves that `script` is a leaf of the P2MR output
/// `script_pubkey`, and returns the leaf version and the leaf hash.
///
/// Returns `None` if the output is not P2MR, if the control block is malformed, if it is that of
/// a tree of a single leaf (which this crate never makes), if the leaf version is not one of
/// the two of [`MrLeafVersion`], or if the Merkle root does not match.
pub fn verify_p2mr_commitment(
    script_pubkey: &Script,
    script: &Script,
    control_block: &[u8],
) -> Option<(MrLeafVersion, TapLeafHash)> {
    if !is_p2mr(script_pubkey) {
        return None;
    }
    let (first, branch) = control_block.split_first()?;
    if first & 1 != 1 || branch.is_empty() || branch.len() % 32 != 0 {
        return None;
    }
    if branch.len() / 32 > MR_MAX_DEPTH {
        return None;
    }
    let version = MrLeafVersion::from_consensus(first & 0xfe)?;
    let leaf_hash = TapLeafHash::from_script(script, version.to_leaf_version());
    let mut node = TapNodeHash::from(leaf_hash);
    for sibling in branch.chunks(32) {
        node = TapNodeHash::from_node_hashes(node, TapNodeHash::from_slice(sibling).ok()?);
    }
    if node.as_byte_array()[..] == script_pubkey.as_bytes()[2..] {
        Some((version, leaf_hash))
    } else {
        None
    }
}

/// The PSBT proprietary key under which the leaf script proven by `control_block` is stored.
pub fn psbt_leaf_script_key(control_block: &[u8]) -> bitcoin::psbt::raw::ProprietaryKey {
    bitcoin::psbt::raw::ProprietaryKey {
        prefix: PSBT_P2MR_PREFIX.to_vec(),
        subtype: PSBT_P2MR_LEAF_SCRIPT_SUBTYPE,
        key: control_block.to_vec(),
    }
}

/// A leaf of an [`Mr`] descriptor with what a spend through it needs.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct MrLeafInfo<'a> {
    /// The leaf.
    pub leaf: &'a MrLeaf,
    /// The depth of the leaf in the tree.
    pub depth: usize,
    /// The leaf script.
    pub script: ScriptBuf,
    /// The leaf hash.
    pub leaf_hash: TapLeafHash,
    /// The serialized control block: `leaf_version | 1`, then the Merkle branch.
    pub control_block: Vec<u8>,
}

/// A Pay-to-Merkle-Root descriptor: `mr(TREE)`. See the [module documentation](self).
///
/// The descriptor has no key of type `Pk`: the parameter is there so that it fits in a
/// [`Descriptor`](crate::Descriptor).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Mr<Pk: MiniscriptKey> {
    tree: MrTree,
    phantom: PhantomData<Pk>,
}

impl<Pk: MiniscriptKey> Mr<Pk> {
    /// Creates a P2MR descriptor from its script tree.
    ///
    /// Errors if the tree is a single leaf, which anyone can spend, or if it is deeper than
    /// [`MR_MAX_DEPTH`].
    pub fn new(tree: MrTree) -> Result<Self, Error> {
        match tree.height() {
            0 => Err(Error::Unexpected(
                "a P2MR tree of a single leaf is spendable by anyone: use two leaves or more"
                    .to_string(),
            )),
            h if h > MR_MAX_DEPTH => Err(Error::MaxRecursiveDepthExceeded),
            _ => Ok(Mr { tree, phantom: PhantomData }),
        }
    }

    /// The script tree.
    pub fn tree(&self) -> &MrTree { &self.tree }

    /// The Merkle root of the script tree: the witness program.
    pub fn merkle_root(&self) -> TapNodeHash { self.tree.walk(&mut Vec::new()) }

    /// The leaves in depth-first order, each with its script, leaf hash and control block.
    pub fn leaves(&self) -> Vec<MrLeafInfo<'_>> {
        let mut leaves = Vec::new();
        self.tree.walk(&mut leaves);
        leaves
            .into_iter()
            .map(|(leaf, branch)| {
                let mut control_block = Vec::with_capacity(1 + 32 * branch.len());
                control_block.push(leaf.leaf_version().control_byte());
                for hash in &branch {
                    control_block.extend_from_slice(hash.as_byte_array());
                }
                MrLeafInfo {
                    leaf,
                    depth: branch.len(),
                    script: leaf.encode(),
                    leaf_hash: leaf.leaf_hash(),
                    control_block,
                }
            })
            .collect()
    }

    /// Iterates over every key of every leaf, in depth-first order.
    pub fn iter_keys(&self) -> impl Iterator<Item = MrKey> + '_ {
        self.leaves()
            .into_iter()
            .flat_map(|info| info.leaf.keys().to_vec())
    }

    fn witness_program(&self) -> WitnessProgram {
        WitnessProgram::new(WitnessVersion::V2, self.merkle_root().as_byte_array())
            .expect("a 32-byte program is valid for witness version 2")
    }

    /// The scriptPubKey: `OP_2 <32-byte Merkle root>`.
    pub fn script_pubkey(&self) -> ScriptBuf {
        ScriptBuf::new_witness_program(&self.witness_program())
    }

    /// The address: the bech32m encoding of the witness program.
    pub fn address(&self, network: Network) -> Address {
        Address::from_witness_program(self.witness_program(), network)
    }

    /// Checks the structure of the descriptor. Every [`Mr`] passes: the constructors check it.
    pub fn sanity_check(&self) -> Result<(), Error> { Ok(()) }

    /// An upper bound on the weight of the witness needed to spend the output, assuming every
    /// SHRINCS signature is a stateless one, the largest.
    pub fn max_weight_to_satisfy(&self) -> Result<Weight, Error> {
        self.max_weight_to_satisfy_with_shrincs_sig_size(SHRINCS_MAX_SIGNATURE_SIZE)
    }

    /// Like [`Mr::max_weight_to_satisfy`], assuming that every SHRINCS signature is at most
    /// `shrincs_sig_size` bytes, without its sighash type byte.
    ///
    /// The bound is that of the most expensive leaf, as for a taproot descriptor.
    pub fn max_weight_to_satisfy_with_shrincs_sig_size(
        &self,
        shrincs_sig_size: usize,
    ) -> Result<Weight, Error> {
        let wu = self
            .leaves()
            .iter()
            .map(|info| Self::leaf_witness_size(info, shrincs_sig_size))
            .max()
            .expect("a tree has a leaf");
        Ok(Weight::from_wu(wu as u64))
    }

    /// The weight of the witness of a spend through the cheapest leaf made only of keys for which
    /// `can_sign` returns true, under the assumption of
    /// [`Mr::max_weight_to_satisfy_with_shrincs_sig_size`]. `None` if no leaf can be satisfied
    /// with those keys.
    pub fn weight_to_satisfy_with_keys<F>(
        &self,
        shrincs_sig_size: usize,
        mut can_sign: F,
    ) -> Option<Weight>
    where
        F: FnMut(&MrKey) -> bool,
    {
        self.leaves()
            .iter()
            .filter(|info| {
                info.leaf.keys().iter().filter(|key| can_sign(key)).count() >= info.leaf.k()
            })
            .map(|info| Self::leaf_witness_size(info, shrincs_sig_size))
            .min()
            .map(|wu| Weight::from_wu(wu as u64))
    }

    fn leaf_witness_size(info: &MrLeafInfo<'_>, shrincs_sig_size: usize) -> usize {
        let script_size = info.script.len();
        let elems = info.leaf.max_satisfaction_witness_elements();
        // The difference between the encoding of the number of witness elements and that of an
        // empty witness, which the transaction weight without witnesses already has.
        (varint_len(elems + 2) - varint_len(0))
            + info.leaf.max_satisfaction_size(shrincs_sig_size)
            + varint_len(script_size)
            + script_size
            + varint_len(info.control_block.len())
            + info.control_block.len()
    }

    /// Converts the descriptor to one over another key type. There is nothing to translate.
    pub fn translate_pk<T, Q, E>(&self, _t: &mut T) -> Result<Mr<Q>, TranslateErr<E>>
    where
        T: Translator<Pk, Q, E>,
        Q: MiniscriptKey,
    {
        Ok(Mr { tree: self.tree.clone(), phantom: PhantomData })
    }
}

impl<Pk: MiniscriptKey + ToPublicKey> Mr<Pk> {
    /// Returns the smallest witness which spends the output using the signatures `satisfier`
    /// has, with an empty `scriptSig`.
    pub fn get_satisfaction<S>(&self, satisfier: &S) -> Result<(Vec<Vec<u8>>, ScriptBuf), Error>
    where
        S: Satisfier<Pk>,
    {
        self.leaves()
            .into_iter()
            .filter_map(|info| {
                let mut wit = info.leaf.satisfy(satisfier)?;
                wit.push(info.script.into_bytes());
                wit.push(info.control_block);
                Some(wit)
            })
            .min_by_key(|wit| witness_size(wit))
            .map(|wit| (wit, ScriptBuf::new()))
            .ok_or(Error::CouldNotSatisfy)
    }
}

impl<Pk: FromStrKey> expression::FromTree for Mr<Pk> {
    fn from_tree(top: &expression::Tree) -> Result<Self, Error> {
        if top.name == "mr" && top.args.len() == 1 {
            Mr::new(MrTree::from_tree(&top.args[0])?)
        } else {
            Err(Error::Unexpected(format!(
                "{}[#{} args] while parsing a P2MR descriptor",
                top.name,
                top.args.len()
            )))
        }
    }
}

impl<Pk: FromStrKey> FromStr for Mr<Pk> {
    type Err = Error;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let desc_str = verify_checksum(s)?;
        expression::check_valid_chars(desc_str)?;
        if desc_str.len() > 4 && desc_str.starts_with("mr(") && desc_str.ends_with(')') {
            let (tree, rest) =
                expression::Tree::from_slice_delim(&desc_str[3..desc_str.len() - 1], 1, '{')?;
            if rest.is_empty() {
                return Mr::new(MrTree::from_tree(&tree)?);
            }
        }
        Err(Error::Unexpected("invalid P2MR descriptor".to_string()))
    }
}

impl<Pk: MiniscriptKey> fmt::Debug for Mr<Pk> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { write!(f, "mr({:?})", self.tree) }
}

impl<Pk: MiniscriptKey> fmt::Display for Mr<Pk> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        use fmt::Write;
        let mut wrapped_f = checksum::Formatter::new(f);
        write!(wrapped_f, "mr({})", self.tree)?;
        wrapped_f.write_checksum_if_not_alt()
    }
}

impl<Pk: MiniscriptKey> Liftable<Pk> for Mr<Pk> {
    // The policy language has no atom for a key of another signature scheme, so each key is
    // lifted as a trivially satisfied condition. This overstates who can spend rather than
    // hiding a spending path.
    fn lift(&self) -> Result<Policy<Pk>, Error> {
        fn lift_tree<Pk: MiniscriptKey>(tree: &MrTree) -> Result<Policy<Pk>, Error> {
            match tree {
                MrTree::Leaf(leaf) => {
                    let keys = (0..leaf.keys().len())
                        .map(|_| Arc::new(Policy::Trivial))
                        .collect();
                    Threshold::new(leaf.k(), keys)
                        .map(Policy::Thresh)
                        .map_err(|e| Error::Unexpected(e.to_string()))
                }
                MrTree::Branch(left, right) => Ok(Policy::Thresh(Threshold::or(
                    Arc::new(lift_tree(left)?),
                    Arc::new(lift_tree(right)?),
                ))),
            }
        }
        Ok(lift_tree(&self.tree)?.normalized())
    }
}

impl<Pk: MiniscriptKey> ForEachKey<Pk> for Mr<Pk> {
    // No key of the descriptor is a `Pk`.
    fn for_each_key<'a, F: FnMut(&'a Pk) -> bool>(&'a self, _pred: F) -> bool { true }
}

#[cfg(test)]
mod tests {
    use bitcoin::taproot::TapNodeHash;

    use super::*;
    use crate::{Descriptor, DescriptorPublicKey};

    fn shrincs(tag: u8) -> String { format!("{:02x}", tag).repeat(48) }
    fn p521(tag: u8) -> String { format!("00{}", format!("{:02x}", tag).repeat(65)) }

    // The x coordinates of G, 2G and 3G: valid x-only secp256k1 keys.
    const SECP_1: &str = "79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798";
    const SECP_2: &str = "c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5";
    const SECP_3: &str = "f9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9";
    // Not an x-only key: x is not below the field size.
    const SECP_INVALID: &str = "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff";

    struct Sigs(Vec<(MrKey, Vec<u8>)>);

    impl<Pk: MiniscriptKey + ToPublicKey> Satisfier<Pk> for Sigs {
        fn lookup_mr_sig(&self, key: &MrKey, _: &TapLeafHash) -> Option<Vec<u8>> {
            self.0
                .iter()
                .find(|(k, _)| k == key)
                .map(|(_, sig)| sig.clone())
        }
    }

    #[test]
    fn leaf_scripts() {
        let s = format!("pk_mr(shrincs({}))", shrincs(0xab));
        let leaf = MrLeaf::from_str(&s).unwrap();
        assert_eq!(leaf.to_string(), s);
        assert_eq!(leaf.leaf_version(), MrLeafVersion::Pqc);
        let script = leaf.encode();
        // <0x01 || 48-byte key> OP_CHECKSIG
        assert_eq!(script.len(), 1 + 49 + 1);
        assert_eq!(script.as_bytes()[..2], [49, P2MR_KEY_TYPE_SHRINCS]);
        assert_eq!(script.len(), leaf.script_size());
        assert_eq!(MrLeaf::parse_script(&script, MrLeafVersion::Pqc), Some(leaf));
        assert_eq!(MrLeaf::parse_script(&script, MrLeafVersion::Ecc), None);

        let s = format!("pk_mr(hybrid({},{}))", shrincs(1), p521(2));
        let leaf = MrLeaf::from_str(&s).unwrap();
        assert_eq!(leaf.to_string(), s);
        assert_eq!(leaf.leaf_version(), MrLeafVersion::Pqc);
        let script = leaf.encode();
        // OP_PUSHDATA1 115 <0x03 || 48-byte key || 66-byte key> OP_CHECKSIG
        assert_eq!(script.len(), 2 + 115 + 1);
        assert_eq!(script.as_bytes()[..3], [0x4c, 115, P2MR_KEY_TYPE_HYBRID]);
        assert_eq!(script.len(), leaf.script_size());
        assert_eq!(MrLeaf::parse_script(&script, MrLeafVersion::Pqc), Some(leaf));

        let s = format!("pk_mr(p521({}))", p521(3));
        let leaf = MrLeaf::from_str(&s).unwrap();
        assert_eq!(leaf.to_string(), s);
        assert_eq!(leaf.leaf_version(), MrLeafVersion::Ecc);
        let script = leaf.encode();
        assert_eq!(script.len(), 1 + 66 + 1);
        assert_eq!(script.len(), leaf.script_size());
        assert_eq!(MrLeaf::parse_script(&script, MrLeafVersion::Ecc), Some(leaf));
        // A P-521 key is not a key of the PQC leaf version.
        assert_eq!(MrLeaf::parse_script(&script, MrLeafVersion::Pqc), None);

        let s = format!(
            "multi_mr(2,shrincs({}),hybrid({},{}),shrincs({}))",
            shrincs(4),
            shrincs(5),
            p521(6),
            shrincs(7)
        );
        let leaf = MrLeaf::from_str(&s).unwrap();
        assert_eq!(leaf.to_string(), s);
        assert_eq!(leaf.k(), 2);
        let script = leaf.encode();
        assert_eq!(script.len(), leaf.script_size());
        assert_eq!(MrLeaf::parse_script(&script, MrLeafVersion::Pqc), Some(leaf));
    }

    #[test]
    fn invalid() {
        MrLeaf::from_str("pk_mr()").unwrap_err();
        MrLeaf::from_str(&format!("pk_mr({})", shrincs(1))).unwrap_err();
        MrLeaf::from_str(&format!("pk_mr(shrincs({}))", "ab".repeat(47))).unwrap_err();
        MrLeaf::from_str(&format!("pk_mr(p521({}))", "ab".repeat(65))).unwrap_err();
        MrLeaf::from_str(&format!("pk_mr(hybrid({}))", shrincs(1))).unwrap_err();
        MrLeaf::from_str(&format!("multi_mr(0,shrincs({}))", shrincs(1))).unwrap_err();
        MrLeaf::from_str(&format!("multi_mr(2,shrincs({}))", shrincs(1))).unwrap_err();
        MrLeaf::from_str(&format!("multi_mr(1,shrincs({0}),shrincs({0}))", shrincs(1)))
            .unwrap_err();
        // The two leaf versions do not mix.
        MrLeaf::from_str(&format!("multi_mr(1,shrincs({}),p521({}))", shrincs(1), p521(2)))
            .unwrap_err();

        type Desc = Descriptor<DescriptorPublicKey>;
        // A single leaf is spendable by anyone.
        Desc::from_str(&format!("mr(pk_mr(shrincs({})))", shrincs(1))).unwrap_err();
        Desc::from_str("mr()").unwrap_err();
        Desc::from_str(&format!("mr({{pk_mr(shrincs({})),pk(A)}})", shrincs(1))).unwrap_err();
    }

    #[test]
    fn descriptor() {
        let s = format!(
            "mr({{pk_mr(shrincs({})),{{pk_mr(hybrid({},{})),pk_mr(p521({}))}}}})",
            shrincs(1),
            shrincs(2),
            p521(3),
            p521(4)
        );
        let desc = Descriptor::<DescriptorPublicKey>::from_str(&s).unwrap();
        assert_eq!(format!("{:#}", desc), s);
        assert_eq!(Descriptor::<DescriptorPublicKey>::from_str(&desc.to_string()).unwrap(), desc);
        desc.sanity_check().unwrap();
        assert!(!desc.has_wildcard());
        assert_eq!(desc.desc_type(), crate::descriptor::DescriptorType::Mr);
        let derived = desc.at_derivation_index(0).unwrap();

        let mr = match &desc {
            Descriptor::Mr(mr) => mr,
            _ => unreachable!(),
        };
        let leaves = mr.leaves();
        assert_eq!(leaves.len(), 3);
        assert_eq!(leaves.iter().map(|l| l.depth).collect::<Vec<_>>(), [1, 2, 2]);

        // The root, computed by hand.
        let h: Vec<TapNodeHash> = leaves.iter().map(|l| l.leaf_hash.into()).collect();
        let root = TapNodeHash::from_node_hashes(h[0], TapNodeHash::from_node_hashes(h[1], h[2]));
        assert_eq!(mr.merkle_root(), root);
        let spk = derived.script_pubkey();
        assert_eq!(spk.as_bytes()[..2], [0x52, 0x20]);
        assert_eq!(&spk.as_bytes()[2..], root.as_byte_array());
        assert!(is_p2mr(&spk));
        assert!(derived
            .address(Network::Signet)
            .unwrap()
            .to_string()
            .starts_with("tb1z"));
        assert!(derived
            .address(Network::Bitcoin)
            .unwrap()
            .to_string()
            .starts_with("bc1z"));

        // Each control block proves its leaf.
        for info in &leaves {
            let cb = &info.control_block;
            assert_eq!(cb.len(), 1 + 32 * info.depth);
            assert_eq!(cb[0], info.leaf.leaf_version().control_byte());
            assert_eq!(cb[0] & 1, 1);
            let mut node = TapNodeHash::from(info.leaf_hash);
            for sibling in cb[1..].chunks(32) {
                node =
                    TapNodeHash::from_node_hashes(node, TapNodeHash::from_slice(sibling).unwrap());
            }
            assert_eq!(node, root);
        }
        assert_eq!(leaves[0].control_block[0], 0xc3);
        assert_eq!(leaves[2].control_block[0], 0xc5);

        // The cheapest leaf with a signature is used.
        let keys: Vec<MrKey> = mr.iter_keys().collect();
        let mr = match &derived {
            Descriptor::Mr(mr) => mr,
            _ => unreachable!(),
        };
        let none = Sigs(vec![]);
        assert!(mr.get_satisfaction(&none).is_err());
        let sigs = Sigs(vec![(keys[0], vec![1; 549]), (keys[2], vec![2; 133])]);
        let (wit, script_sig) = mr.get_satisfaction(&sigs).unwrap();
        assert!(script_sig.is_empty());
        assert_eq!(wit.len(), 3);
        assert_eq!(wit[0], vec![2; 133]);
        assert_eq!(wit[1], leaves[2].script.to_bytes());
        assert_eq!(wit[2], leaves[2].control_block);
        let sigs = Sigs(vec![(keys[0], vec![1; 549])]);
        let (wit, _) = mr.get_satisfaction(&sigs).unwrap();
        assert_eq!(wit[1], leaves[0].script.to_bytes());

        // Weights: elements count, signature, script, control block.
        let max = desc.max_weight_to_satisfy().unwrap().to_wu() as usize;
        // The hybrid leaf with a stateless SHRINCS signature is the largest.
        assert_eq!(max, (3 + 132 + 5777 + 1) + (1 + 118) + (1 + 65));
        // At the level of `Descriptor` the size includes the sighash type byte.
        let small = desc
            .max_weight_to_satisfy_with_shrincs_sig_size(549)
            .unwrap()
            .to_wu() as usize;
        assert_eq!(small, (3 + 132 + 548 + 1) + (1 + 118) + (1 + 65));
        let ecc = mr
            .weight_to_satisfy_with_keys(548, |key| matches!(key, MrKey::P521(..)))
            .unwrap()
            .to_wu() as usize;
        assert_eq!(ecc, (1 + 133) + (1 + 68) + (1 + 65));
    }

    #[test]
    fn satisfy_ignores_empty_signatures() {
        let leaf = MrLeaf::from_str(&format!(
            "multi_mr(2,shrincs({}),shrincs({}),shrincs({}))",
            shrincs(1),
            shrincs(2),
            shrincs(3)
        ))
        .unwrap();
        let (k1, k2, k3) = (leaf.keys[0].clone(), leaf.keys[1].clone(), leaf.keys[2].clone());
        let (sig1, sig3) = (vec![0x11u8; 100], vec![0x33u8; 100]);

        // An empty vector for the second key is no signature: the two real ones are used, and
        // the second key takes an empty item because it does not sign.
        let sat = Sigs(vec![
            (k1.clone(), sig1.clone()),
            (k2.clone(), vec![]),
            (k3, sig3.clone()),
        ]);
        let wit = leaf.satisfy::<bitcoin::PublicKey, _>(&sat).unwrap();
        assert_eq!(wit, vec![sig3, vec![], sig1.clone()]);

        // One real signature and one empty vector are fewer than k signatures.
        let sat = Sigs(vec![(k1, sig1), (k2, vec![])]);
        assert_eq!(leaf.satisfy::<bitcoin::PublicKey, _>(&sat), None);
    }

    #[test]
    fn psbt_update_and_finalize() {
        use bitcoin::{absolute, transaction, Amount, OutPoint, Psbt, Transaction, TxIn, TxOut};

        use crate::psbt::{PsbtExt, PsbtInputExt, PsbtOutputExt};

        let s = format!("mr({{pk_mr(shrincs({})),pk_mr(p521({}))}})", shrincs(1), p521(2));
        let desc = Descriptor::<DescriptorPublicKey>::from_str(&s).unwrap();
        let derived = desc.at_derivation_index(0).unwrap();
        let spk = derived.script_pubkey();
        let tx = Transaction {
            version: transaction::Version::TWO,
            lock_time: absolute::LockTime::ZERO,
            input: vec![TxIn { previous_output: OutPoint::null(), ..Default::default() }],
            output: vec![TxOut { value: Amount::from_sat(1000), script_pubkey: spk.clone() }],
        };
        let mut psbt = Psbt::from_unsigned_tx(tx).unwrap();
        psbt.inputs[0].witness_utxo =
            Some(TxOut { value: Amount::from_sat(2000), script_pubkey: spk.clone() });
        psbt.inputs[0]
            .update_with_descriptor_unchecked(&derived)
            .unwrap();
        psbt.outputs[0]
            .update_with_descriptor_unchecked(&derived)
            .unwrap();

        // The input has both leaves, the output nothing.
        let mr = match &desc {
            Descriptor::Mr(mr) => mr,
            _ => unreachable!(),
        };
        let leaves = mr.leaves();
        assert_eq!(psbt.inputs[0].proprietary.len(), 2);
        assert!(psbt.outputs[0].proprietary.is_empty());
        for info in &leaves {
            assert_eq!(
                psbt.inputs[0].proprietary[&psbt_leaf_script_key(&info.control_block)],
                info.script.to_bytes()
            );
            assert_eq!(
                verify_p2mr_commitment(&spk, &info.script, &info.control_block),
                Some((info.leaf.leaf_version(), info.leaf_hash))
            );
        }
        // A control block for another script, or one of a single leaf, proves nothing.
        assert_eq!(verify_p2mr_commitment(&spk, &leaves[0].script, &leaves[1].control_block), None);
        assert_eq!(verify_p2mr_commitment(&spk, &leaves[0].script, &[0xc3]), None);

        // Without a signature the input cannot be finalized.
        let secp = bitcoin::secp256k1::Secp256k1::verification_only();
        assert!(psbt.clone().finalize_mut(&secp).is_err());

        // With one, the witness goes through the leaf of its key.
        let key = leaves[1].leaf.keys()[0];
        psbt.inputs[0]
            .proprietary
            .insert(key.psbt_sig_key(&leaves[1].leaf_hash), vec![7; 132]);
        psbt.finalize_mut(&secp).unwrap();
        let witness = psbt.inputs[0]
            .final_script_witness
            .as_ref()
            .unwrap()
            .to_vec();
        assert_eq!(
            witness,
            [
                vec![7; 132],
                leaves[1].script.to_bytes(),
                leaves[1].control_block.clone()
            ]
        );
    }

    #[test]
    fn secp256k1_hybrid_keys() {
        use super::super::mux::SHRINCS_PUBLIC_KEY_SIZE;

        let secp1 = XOnlyPublicKey::from_str(SECP_1).unwrap();

        // PQC type 0x07: 07 || SHRINCS || P-521 || secp256k1, 147 bytes.
        let s = format!("pk_mr(hybrid({},{},{}))", shrincs(1), p521(2), SECP_1);
        let leaf = MrLeaf::from_str(&s).unwrap();
        assert_eq!(leaf.to_string(), s);
        assert_eq!(leaf.leaf_version(), MrLeafVersion::Pqc);
        let key = leaf.keys()[0];
        assert!(matches!(key, MrKey::HybridSecp256k1(..)));
        assert_eq!(key.encoded_len(), 147);
        assert_eq!(key.key_type(), Some(P2MR_KEY_TYPE_HYBRID_SECP256K1));
        assert_eq!(key.key_version(), 0x07);
        assert_eq!(key.shrincs().unwrap().to_string(), shrincs(1));
        assert_eq!(key.p521().unwrap().to_string(), p521(2));
        assert_eq!(key.secp256k1(), Some(&secp1));
        let bytes = key.to_bytes();
        assert_eq!(bytes.len(), 147);
        assert_eq!(bytes[0], 0x07);
        assert_eq!(bytes[1..49], [1; SHRINCS_PUBLIC_KEY_SIZE]);
        assert_eq!(bytes[49..115], key.p521().unwrap().as_bytes()[..]);
        assert_eq!(bytes[115..], secp1.serialize());
        let script = leaf.encode();
        // OP_PUSHDATA1 147 <key> OP_CHECKSIG
        assert_eq!(script.len(), 2 + 147 + 1);
        assert_eq!(script.as_bytes()[..3], [0x4c, 147, 0x07]);
        assert_eq!(script.len(), leaf.script_size());
        assert_eq!(MrLeaf::parse_script(&script, MrLeafVersion::Pqc), Some(leaf));
        assert_eq!(MrLeaf::parse_script(&script, MrLeafVersion::Ecc), None);
        assert_eq!(key.max_sig_size(5777), 64 + 132 + 5777 + 1);
        assert!(key.max_sig_size(SHRINCS_MAX_SIGNATURE_SIZE) <= P2MR_PQC_MAX_STACK_ELEMENT_SIZE);

        // ECC 98-byte key: P-521 || secp256k1.
        let s = format!("pk_mr(p521({},{}))", p521(3), SECP_1);
        let leaf = MrLeaf::from_str(&s).unwrap();
        assert_eq!(leaf.to_string(), s);
        assert_eq!(leaf.leaf_version(), MrLeafVersion::Ecc);
        let key = leaf.keys()[0];
        assert!(matches!(key, MrKey::P521Secp256k1(..)));
        assert_eq!(key.encoded_len(), P521_SECP256K1_PUBLIC_KEY_SIZE);
        assert_eq!(key.key_type(), None);
        assert_eq!(key.key_version(), P2MR_ECC_KEY_VERSION_P521_SECP256K1);
        assert_eq!(key.key_version(), 0x06);
        assert_eq!(key.shrincs(), None);
        assert_eq!(key.p521().unwrap().to_string(), p521(3));
        assert_eq!(key.secp256k1(), Some(&secp1));
        let bytes = key.to_bytes();
        assert_eq!(bytes.len(), 98);
        assert_eq!(bytes[..66], key.p521().unwrap().as_bytes()[..]);
        assert_eq!(bytes[66..], secp1.serialize());
        let script = leaf.encode();
        assert_eq!(script.len(), 2 + 98 + 1);
        assert_eq!(script.as_bytes()[..2], [0x4c, 98]);
        assert_eq!(script.len(), leaf.script_size());
        assert_eq!(MrLeaf::parse_script(&script, MrLeafVersion::Ecc), Some(leaf));
        assert_eq!(MrLeaf::parse_script(&script, MrLeafVersion::Pqc), None);
        assert_eq!(key.max_sig_size(5777), 197);

        // The keys without secp256k1 are unchanged.
        let key =
            MrKey::from_tree(&expression::Tree::from_str(&format!("p521({})", p521(3))).unwrap())
                .unwrap();
        assert_eq!(key.key_version(), P2MR_ECC_KEY_VERSION_P521);
        assert_eq!(key.key_type(), None);
        assert_eq!(key.secp256k1(), None);
        let key = MrKey::from_tree(
            &expression::Tree::from_str(&format!("hybrid({},{})", shrincs(1), p521(3))).unwrap(),
        )
        .unwrap();
        assert_eq!(key.key_type(), Some(P2MR_KEY_TYPE_HYBRID));
        assert_eq!(key.key_version(), P2MR_KEY_TYPE_HYBRID);
        assert_eq!(key.secp256k1(), None);

        // multi_mr over every PQC key type, and over both ECC key types.
        let s = format!(
            "multi_mr(2,shrincs({}),hybrid({},{}),hybrid({},{},{}),hybrid({},{},{}))",
            shrincs(4),
            shrincs(5),
            p521(6),
            shrincs(7),
            p521(8),
            SECP_1,
            shrincs(7),
            p521(8),
            SECP_2
        );
        let leaf = MrLeaf::from_str(&s).unwrap();
        assert_eq!(leaf.to_string(), s);
        let script = leaf.encode();
        assert_eq!(script.len(), leaf.script_size());
        assert_eq!(MrLeaf::parse_script(&script, MrLeafVersion::Pqc), Some(leaf.clone()));
        // The two largest signatures: two 0x07 keys.
        assert_eq!(leaf.max_satisfaction_size(5777), 2 * (3 + 5974) + 2);

        let s = format!(
            "multi_mr(1,p521({}),p521({},{}),p521({},{}))",
            p521(1),
            p521(2),
            SECP_2,
            p521(3),
            SECP_3
        );
        let leaf = MrLeaf::from_str(&s).unwrap();
        assert_eq!(leaf.to_string(), s);
        assert_eq!(leaf.leaf_version(), MrLeafVersion::Ecc);
        let script = leaf.encode();
        assert_eq!(script.len(), leaf.script_size());
        assert_eq!(MrLeaf::parse_script(&script, MrLeafVersion::Ecc), Some(leaf.clone()));
        assert_eq!(leaf.max_satisfaction_size(5777), (1 + 197) + 2);
        // The same P-521 key with and without a secp256k1 key is two distinct keys.
        MrLeaf::from_str(&format!("multi_mr(1,p521({0}),p521({0},{1}))", p521(1), SECP_1)).unwrap();
    }

    #[test]
    fn secp256k1_hybrid_invalid() {
        use super::super::mux::SHRINCS_PUBLIC_KEY_SIZE;

        assert!(XOnlyPublicKey::from_str(SECP_INVALID).is_err());
        // Wrong number of arguments.
        MrLeaf::from_str(&format!(
            "pk_mr(hybrid({},{},{},{}))",
            shrincs(1),
            p521(2),
            SECP_1,
            SECP_2
        ))
        .unwrap_err();
        MrLeaf::from_str(&format!("pk_mr(p521({},{},{}))", p521(2), SECP_1, SECP_2)).unwrap_err();
        MrLeaf::from_str(&format!("pk_mr(shrincs({},{}))", shrincs(1), SECP_1)).unwrap_err();
        // Bad secp256k1 hex: too short, too long, not hex, not a valid x-only key.
        for bad in [
            &SECP_1[..62],
            &format!("{}00", SECP_1)[..],
            &"zz".repeat(32)[..],
            SECP_INVALID,
        ] {
            MrLeaf::from_str(&format!("pk_mr(hybrid({},{},{}))", shrincs(1), p521(2), bad))
                .unwrap_err();
            MrLeaf::from_str(&format!("pk_mr(p521({},{}))", p521(2), bad)).unwrap_err();
        }
        // Bad P-521 or SHRINCS hex next to a valid secp256k1 key.
        MrLeaf::from_str(&format!("pk_mr(p521({},{}))", "ab".repeat(65), SECP_1)).unwrap_err();
        MrLeaf::from_str(&format!("pk_mr(hybrid({},{},{}))", "ab".repeat(47), p521(2), SECP_1))
            .unwrap_err();
        // The two leaf versions do not mix.
        MrLeaf::from_str(&format!(
            "multi_mr(1,hybrid({},{},{}),p521({},{}))",
            shrincs(1),
            p521(2),
            SECP_1,
            p521(3),
            SECP_2
        ))
        .unwrap_err();
        MrLeaf::from_str(&format!(
            "multi_mr(1,shrincs({}),p521({},{}))",
            shrincs(1),
            p521(3),
            SECP_2
        ))
        .unwrap_err();
        MrLeaf::from_str(&format!(
            "multi_mr(1,hybrid({},{},{}),p521({}))",
            shrincs(1),
            p521(2),
            SECP_1,
            p521(3)
        ))
        .unwrap_err();
        MrLeaf::from_str(&format!("multi_mr(1,p521({0},{1}),p521({0},{1}))", p521(1), SECP_1))
            .unwrap_err();

        // Script bytes.
        let secp = XOnlyPublicKey::from_str(SECP_1).unwrap().serialize();
        let mut pqc = vec![P2MR_KEY_TYPE_HYBRID_SECP256K1];
        pqc.extend_from_slice(&[1; SHRINCS_PUBLIC_KEY_SIZE]);
        pqc.extend_from_slice(&[0; P521_PUBLIC_KEY_SIZE]);
        pqc.extend_from_slice(&secp);
        assert!(MrKey::from_bytes(&pqc, MrLeafVersion::Pqc).is_some());
        assert!(MrKey::from_bytes(&pqc[..146], MrLeafVersion::Pqc).is_none());
        assert!(MrKey::from_bytes(&[&pqc[..], &[0]].concat(), MrLeafVersion::Pqc).is_none());
        // A 0x03 type byte on a 147-byte key, and a 0x07 one on a 115-byte key, are malformed.
        let mut wrong = pqc.clone();
        wrong[0] = P2MR_KEY_TYPE_HYBRID;
        assert!(MrKey::from_bytes(&wrong, MrLeafVersion::Pqc).is_none());
        assert!(MrKey::from_bytes(&pqc[..115], MrLeafVersion::Pqc).is_none());
        // Unknown types.
        for ty in [0x02, 0x04, 0x05, 0x06] {
            wrong[0] = ty;
            assert!(MrKey::from_bytes(&wrong, MrLeafVersion::Pqc).is_none());
        }
        let mut bad = pqc.clone();
        bad[115..].copy_from_slice(&[0xff; 32]);
        assert!(MrKey::from_bytes(&bad, MrLeafVersion::Pqc).is_none());

        let ecc = &pqc[49..];
        assert_eq!(ecc.len(), 98);
        assert!(matches!(
            MrKey::from_bytes(ecc, MrLeafVersion::Ecc),
            Some(MrKey::P521Secp256k1(..))
        ));
        assert!(MrKey::from_bytes(ecc, MrLeafVersion::Pqc).is_none());
        assert!(MrKey::from_bytes(&ecc[..97], MrLeafVersion::Ecc).is_none());
        assert!(MrKey::from_bytes(&[ecc, &[0]].concat(), MrLeafVersion::Ecc).is_none());
        assert!(MrKey::from_bytes(&bad[49..], MrLeafVersion::Ecc).is_none());
        assert!(MrKey::from_bytes(&pqc, MrLeafVersion::Ecc).is_none());
    }

    #[test]
    fn secp256k1_hybrid_descriptor_and_weights() {
        let s = format!(
            "mr({{pk_mr(hybrid({},{},{})),{{pk_mr(p521({},{})),multi_mr(1,p521({}),p521({},{}))}}}})",
            shrincs(1),
            p521(2),
            SECP_1,
            p521(3),
            SECP_2,
            p521(4),
            p521(5),
            SECP_3
        );
        let desc = Descriptor::<DescriptorPublicKey>::from_str(&s).unwrap();
        assert_eq!(format!("{:#}", desc), s);
        assert_eq!(Descriptor::<DescriptorPublicKey>::from_str(&desc.to_string()).unwrap(), desc);
        desc.sanity_check().unwrap();
        let mr = match &desc {
            Descriptor::Mr(mr) => mr,
            _ => unreachable!(),
        };
        let leaves = mr.leaves();
        assert_eq!(leaves.len(), 3);
        assert_eq!(leaves[0].control_block[0], 0xc3);
        assert_eq!(leaves[1].control_block[0], 0xc5);
        assert_eq!(leaves[2].control_block[0], 0xc5);
        // Every leaf script parses back to its leaf, and its control block proves it.
        let spk = mr.script_pubkey();
        for info in &leaves {
            let version = info.leaf.leaf_version();
            assert_eq!(MrLeaf::parse_script(&info.script, version).as_ref(), Some(info.leaf));
            assert_eq!(
                verify_p2mr_commitment(&spk, &info.script, &info.control_block),
                Some((version, info.leaf_hash))
            );
        }
        let keys: Vec<MrKey> = mr.iter_keys().collect();
        assert_eq!(keys.len(), 4);
        assert_eq!(keys.iter().filter(|k| k.secp256k1().is_some()).count(), 3);

        // Weights: elements count, signature, script, control block.
        let max = desc.max_weight_to_satisfy().unwrap().to_wu() as usize;
        assert_eq!(max, (3 + 64 + 132 + 5777 + 1) + (1 + 150) + (1 + 33));
        let small = desc
            .max_weight_to_satisfy_with_shrincs_sig_size(549)
            .unwrap()
            .to_wu() as usize;
        assert_eq!(small, (3 + 64 + 132 + 548 + 1) + (1 + 150) + (1 + 33));
        let ecc = mr
            .weight_to_satisfy_with_keys(548, |key| matches!(key, MrKey::P521Secp256k1(..)))
            .unwrap()
            .to_wu() as usize;
        assert_eq!(ecc, (1 + 197) + (1 + 101) + (1 + 65));
        let multi_script = 1 + 66 + 1 + 2 + 98 + 1 + 1 + 1;
        assert_eq!(leaves[2].script.len(), multi_script);
        let multi = mr
            .weight_to_satisfy_with_keys(548, |key| key == &keys[2])
            .unwrap()
            .to_wu() as usize;
        // Two elements and the larger signature, of the hybrid key, plus an empty item.
        assert_eq!(multi, (1 + 197) + 1 + (1 + multi_script) + (1 + 65));
    }

    #[test]
    fn secp256k1_hybrid_psbt_finalize() {
        use bitcoin::{absolute, transaction, Amount, OutPoint, Psbt, Transaction, TxIn, TxOut};

        use crate::psbt::{PsbtExt, PsbtInputExt};

        let s = format!(
            "mr({{pk_mr(hybrid({},{},{})),multi_mr(2,p521({},{}),p521({},{}))}})",
            shrincs(1),
            p521(2),
            SECP_1,
            p521(3),
            SECP_2,
            p521(4),
            SECP_3
        );
        let desc = Descriptor::<DescriptorPublicKey>::from_str(&s).unwrap();
        let derived = desc.at_derivation_index(0).unwrap();
        let spk = derived.script_pubkey();
        let tx = Transaction {
            version: transaction::Version::TWO,
            lock_time: absolute::LockTime::ZERO,
            input: vec![TxIn { previous_output: OutPoint::null(), ..Default::default() }],
            output: vec![TxOut { value: Amount::from_sat(1000), script_pubkey: spk.clone() }],
        };
        let mut psbt = Psbt::from_unsigned_tx(tx).unwrap();
        psbt.inputs[0].witness_utxo =
            Some(TxOut { value: Amount::from_sat(2000), script_pubkey: spk.clone() });
        psbt.inputs[0]
            .update_with_descriptor_unchecked(&derived)
            .unwrap();
        let mr = match &desc {
            Descriptor::Mr(mr) => mr,
            _ => unreachable!(),
        };
        let leaves = mr.leaves();
        assert_eq!(psbt.inputs[0].proprietary.len(), 2);
        let secp = bitcoin::secp256k1::Secp256k1::verification_only();

        // The PQC leaf, with a signature of 64 + 132 + 548 + 1 bytes.
        let hybrid = leaves[0].leaf.keys()[0];
        let sig_key = hybrid.psbt_sig_key(&leaves[0].leaf_hash);
        assert_eq!(sig_key.key.len(), 147 + 32);
        let mut pqc = psbt.clone();
        pqc.inputs[0]
            .proprietary
            .insert(sig_key, vec![1; 64 + 132 + 548 + 1]);
        pqc.finalize_mut(&secp).unwrap();
        let witness = pqc.inputs[0]
            .final_script_witness
            .as_ref()
            .unwrap()
            .to_vec();
        assert_eq!(
            witness,
            [
                vec![1; 745],
                leaves[0].script.to_bytes(),
                leaves[0].control_block.clone()
            ]
        );

        // The 2-of-2 ECC leaf, one signature with an explicit sighash type and one without. With
        // only one of them it cannot be finalized.
        let (k1, k2) = (leaves[1].leaf.keys()[0], leaves[1].leaf.keys()[1]);
        assert_eq!(k1.psbt_sig_key(&leaves[1].leaf_hash).key.len(), 98 + 32);
        psbt.inputs[0]
            .proprietary
            .insert(k1.psbt_sig_key(&leaves[1].leaf_hash), vec![2; 196]);
        assert!(psbt.clone().finalize_mut(&secp).is_err());
        psbt.inputs[0]
            .proprietary
            .insert(k2.psbt_sig_key(&leaves[1].leaf_hash), vec![3; 197]);
        psbt.finalize_mut(&secp).unwrap();
        let witness = psbt.inputs[0]
            .final_script_witness
            .as_ref()
            .unwrap()
            .to_vec();
        // The signature for the first key is the top of the stack.
        assert_eq!(
            witness,
            [
                vec![3; 197],
                vec![2; 196],
                leaves[1].script.to_bytes(),
                leaves[1].control_block.clone()
            ]
        );
    }
}
