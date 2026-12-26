---
id: FND-264609
task: TASK-977489
lease: LSE-305512
type: docs
title: DescriptorType::segwit_version doc comment omits V1 and V2 cases
claim: The doc comment for DescriptorType::segwit_version documents only the V0 return case but the method also returns V1 (for Tr) and V2 (for Mr) descriptor types.
targets:
  - COD-net-miniscript-descriptor-mr-variant
baseline: R4
pins:
  - PIN-R4-net-miniscript
claimed_severity: informational
assumptions:
  - Static source inspection only; no build or test executed.
evidence:
  - src/descriptor/mod.rs lines 155-168 at commit 5365f5e14b8cd98ed564e226441faf93ed03565c
  - Doc comment: "This will return Some(WitnessVersion::V0) whether it is 'native' segwitv0 or 'wrapped' p2sh segwit."
  - Match arms: Tr => V1, Mr => V2, segwit types => V0, legacy => None
  - V1 and V2 cases are undocumented in the doc comment
finder_confidence: 1.0
summary: "The DescriptorType::segwit_version doc comment mentions only the V0 case. The method actually returns V1 for taproot (Tr) and V2 for P2MR (Mr) descriptors, both undocumented."
links:
  cites: []
---

## What the text says

The `DescriptorType::segwit_version` method doc comment states: "This will return `Some(WitnessVersion::V0)` whether it is 'native' segwitv0 or 'wrapped' p2sh segwit."

## The issue

The method returns four different outcomes: `None` for legacy types, `Some(V0)` for segwit types, `Some(V1)` for taproot (Tr), and `Some(V2)` for P2MR (Mr). The doc comment documents only the V0 case, omitting the V1 and V2 return values entirely.

## Does it matter

Callers reading only the doc comment would not know that the method can return V1 or V2, which are distinct witness versions with different encoding and validation semantics. This could lead to incorrect assumptions about the method's behavior for non-segwit descriptor types.

## What would fix it

Update the doc comment to document all return cases:
```rust
/// Returns the segwit version implied by the descriptor type.
///
/// Returns `Some(WitnessVersion::V0)` for native and wrapped segwit (Wpkh, ShWpkh, Wsh, ShWsh, etc.),
/// `Some(WitnessVersion::V1)` for taproot (Tr), `Some(WitnessVersion::V2)` for P2MR (Mr),
/// and `None` for legacy non-segwit types (Bare, Sh, Pkh, ShSortedMulti).
```

## Words I introduce

None.

## Evidence

Source: src/descriptor/mod.rs at PIN-R4-net-miniscript (commit 5365f5e14b8cd98ed564e226441faf93ed03565c), lines 155-168.

The method implementation shows all four return paths, but the doc comment above it mentions only V0.
