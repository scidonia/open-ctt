# Open CTT

One type theory, many languages of realisers.

This package contains the generic Lean theory described in
`docs/open-ctt-research-handoff.md`. It is independent of any operational
semantics; the bridge to `imperative-ctt` lives in the separate `bridge/`
integration package so that the core builds alone.

## Package layout

| Module | Contents |
| --- | --- |
| `OpenCTT.Core.Realisation` | `Model`, `Same`, `Supports`, the tagged PER, the quotient embedding into the behaviour carrier, and the non-unique-middle negative control |
| `OpenCTT.Core.Support` | `RelComp` and `SameComp`, the exact coverage theorem `sameComp_iff`, the support condition `sameComp_eq_iff_supportCoverage`, the support preorder `⪯`, total/partial compiler and validator corollaries, and the `keep`/`clear` counterexample |
| `OpenCTT.Core.Extension` | `extendFamily`, canonical tagged inclusion, preservation and reflection of old relations and membership, and support growth |
| `OpenCTT.Examples.Booleans` | The function-type trap: `false`-only old languages, agreement on currently producible inputs, and the fixed-domain design with an explicitly restricted old interface |
| `OpenCTT.Tests.Axioms` | `#print axioms` census for the exported theorems |
| `bridge/OpenCTTBridge` | Separate integration target over `imperative-ctt` at `1c8a8999af5b8914c389d64ee2dfa59ddf3f9e1a` |

## Main statements

For models `C Z L : Model V`:

- `Same C Z p q` and `Same Z L q r` compose to `Same C L p r` by uniqueness of
  the middle program's behaviour (`same_trans`).
- `sameComp_iff`:
  ```
  (∃ q, Same C Z p q ∧ Same Z L q r) ↔
    ∃ a, C.realises p a ∧ L.realises r a ∧ Supports Z a
  ```
- `sameComp_eq_iff_supportCoverage`:
  ```
  (∀ p r, SameComp C Z L p r ↔ Same C L p r) ↔
    (∀ a, Supports C a → Supports L a → Supports Z a)
  ```
- `supportsSubset_of_totalCompiler`, `supports_of_partialCompiler` and
  `supports_of_validator` give the support preorder from a behaviour-preserving
  compiler or a validator witness.

For language families, `TaggedQuotient` is the quotient of the tagged PER's
domain; `taggedQuotientToCarrier` is injective and its image is exactly the
union of the language supports. `taggedRel_extend_iff` and
`taggedPER_mem_inclusion_iff` give conservative extension under fresh language
tags, while `taggedSupport_extend_new` records that global support may grow.

The `keep`/`clear` example proves that a middle language implementing only
`keep` fails exact coverage for the `clear` endpoint equality, that completed
triangles still commute, that extending that same language with `clear` gives
factorisation, and that adding a fresh language tag with `clear` is a different
operation which leaves the old middle language unsupported for `clear`.

## Build and replay

Lean builds and checks run on a Cloud worker, not on the development host:

```bash
lake build                      # core library; includes Axioms audit
cd bridge && lake build         # integration target over imperative-ctt
```

Exact pins:

- Lean `4.35.0` (`lean-toolchain`)
- `imperative-ctt` `1c8a8999af5b8914c389d64ee2dfa59ddf3f9e1a` (`bridge/lakefile.toml`)

The `#print axioms` output for the core lives in `OpenCTT/Tests/Axioms.lean`;
the bridge audit is `OpenCTTBridge/Tests/Axioms.lean`.
