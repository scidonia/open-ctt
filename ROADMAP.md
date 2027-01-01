# Research programme roadmap

This roadmap continues the Open CTT research programme after the initial core and
heterogeneous-equality work. The north star is the FIFO replacement chain: a client
proved against a public FIFO interface, with later circular-buffer, two-stack and
lowered implementations obtaining replacement through `OpenCTT.Same` and common
realisation without touching the client proof.

The first completed phase is issue #1: coinductive equality of deterministic partial
servers, factorisation through a common realised history behaviour, representation
independence and the queue controls. The next phase is the resource experiment from
issue #2: a `Server(I,O,P,Q)` protocol with a caller-owned cell, a one-request
ownership and progress rule, a frozen client proof, a third representation, and
rejection controls. Later phases add open linking, directed refinement and concurrency.

The collector starts from the coinductive interactive baseline; `I1` completes and
verifies that baseline. `F1` is independent of the interactive work and can proceed in
parallel. Resource, linking, refinement and concurrency items are separate proof slices
with disjoint owned paths; `X1` wires the modules into the default build and the axiom
audit. Every Lean item runs through `scidonia-lean-proof-review` on a Cloud worker under
the pinned Lean 4.35.0 toolchain; local Lean builds are not used.

## External repositories

The programme also depends on evidence held by the other Scidonia repositories:

- `imperative-ctt`: reusable procedure factorisation, resource and dependent
  substitution results from `dag/dependent-substitution`, and an operational semantics
  suitable for resource-transfer obligations.
- `spec-transport`: replayable C, Zig and LLVM correspondence, including the neutral
  decoder and candidate-validation interface for resource-aware boundary adapters.
- `Sealean`, `zigolean` and `lean-llvm`: execution, representation, frame and adequacy
  proofs for the third representation and lowered languages.
- `metamorph-ctt`: candidate representation changes and optimisation certificates for
  the replacement experiments.

Those repositories own their local semantics and proofs; Open CTT keeps the generic
judgements, type constructors, composition laws and counterexamples independent of
particular operational semantics.

## Roadmap block

```json
{
  "version": 2,
  "amendments": [
    {
      "revision": 2,
      "source": "#proposal",
      "reason": "wiki handoff identifies AGENTS.md layout as stale and unowned",
      "changes": [
        {
          "item": "X1",
          "field": "ownedPaths",
          "kind": "scope",
          "from": [
            "OpenCTT.lean",
            "OpenCTT/Tests/Axioms.lean",
            "README.md",
            "docs"
          ],
          "to": [
            "OpenCTT.lean",
            "OpenCTT/Tests/Axioms.lean",
            "README.md",
            "docs",
            "AGENTS.md"
          ]
        }
      ]
    }
  ],
  "collector": "dag/research-programme",
  "base": "f2421476147aaf9a26bbdb6a65d8731d85f3348f",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "lake build && (cd bridge && lake build)",
  "interfaces": [
    {
      "id": "INTERACTIVE",
      "name": "deterministic partial machine, coinductive bisimulation and history behaviour API",
      "owner": "I1",
      "surface": [
        "OpenCTT/Interactive/"
      ]
    },
    {
      "id": "CELL",
      "name": "caller-owned cell resource boundary and one-request server rule",
      "owner": "R1",
      "surface": [
        "OpenCTT/Resources/Server.lean",
        "OpenCTT/Resources/Cell.lean"
      ]
    }
  ],
  "settlements": [
    {
      "interface": "INTERACTIVE",
      "commit": "1aefaaf",
      "reason": "I1 landed interactive machine and behaviour API on collector"
    },
    {
      "interface": "CELL",
      "commit": "2ae6299",
      "reason": "R1 landed resource protocol and caller-owned cell interface on collector"
    }
  ],
  "items": [
    {
      "id": "I1",
      "title": "Complete coinductive interactive server theory",
      "outcome": "Issue #1 is complete: representation independence for admitted request and response PERs, a bounded FIFO reference implementation, circular-buffer and two-stack queue implementations, a third-representation replacement argument, controls for the failing server, spin, ring exposure and representative splitting, and a verified single-machine build.",
      "dependsOn": [],
      "ownedPaths": [
        "OpenCTT/Interactive/",
        "OpenCTT/Examples/Queue.lean",
        "OpenCTT/Examples/Interactive.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "lake build OpenCTT.Interactive modules on a Cloud worker",
        "queue examples for reference, circular buffer and two-stack implementations",
        "counterexample modules for the four controls",
        "no sorryAx and only the allowed axiom set"
      ],
      "commit": "interactive: complete coinductive server theory and queue controls"
    },
    {
      "id": "F1",
      "title": "Directed refinement laws",
      "outcome": "A nondeterministic specification and a deterministic choice-resolving implementation are modelled in Open CTT; the refinement laws that follow from type inclusion and those that require a separate preorder are stated and proved, with explicit counterexamples where inclusion is insufficient.",
      "dependsOn": [],
      "ownedPaths": [
        "OpenCTT/Refinement/",
        "OpenCTT/Examples/Refinement.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "refinement law statements and proofs on a Cloud worker",
        "counterexamples separating type inclusion from a separate refinement preorder",
        "axiom report within the repository policy"
      ],
      "commit": "refinement: characterise directed refinement laws"
    },
    {
      "id": "R1",
      "title": "Resource protocol and caller-owned cell rule",
      "outcome": "The Server(I,O,P,Q) protocol and the boundary relation for public state, private queue representations and transferred resources are defined; the caller-owned cell one-request rule proves safe progress, preservation of every permitted frame, return of ownership and closure of the successor relation.",
      "dependsOn": [
        "I1"
      ],
      "consumes": [
        "INTERACTIVE"
      ],
      "ownedPaths": [
        "OpenCTT/Resources/Server.lean",
        "OpenCTT/Resources/Cell.lean",
        "OpenCTT/Examples/CellServer.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "boundary relation and public observation statement",
        "one-request safe progress, frame preservation, ownership return and successor closure proofs",
        "Cloud worker build and axiom report"
      ],
      "commit": "resources: add server protocol and caller-owned cell rule"
    },
    {
      "id": "N1",
      "title": "Resource rejection controls",
      "outcome": "Three resource-server counterexamples reject a server that returns the right replies while corrupting a framed cell, one that silently retains ownership, and one that diverges on a later request; each failure names the exact obligation that breaks.",
      "dependsOn": [
        "R1"
      ],
      "consumes": [
        "CELL"
      ],
      "ownedPaths": [
        "OpenCTT/Resources/Rejections.lean",
        "OpenCTT/Examples/CellRejections.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "three executable counterexample witnesses",
        "failure of the named one-request obligations",
        "Cloud worker build and axiom report"
      ],
      "commit": "resources: add rejection controls for caller-owned cell"
    },
    {
      "id": "C1",
      "title": "Frozen client proof for caller-owned cell reuse",
      "outcome": "A client branches on the first reply, reads and reuses the returned caller-owned cell and issues another request; its public specification and proof are frozen before the third representation is introduced.",
      "dependsOn": [
        "R1"
      ],
      "consumes": [
        "CELL"
      ],
      "ownedPaths": [
        "OpenCTT/Resources/Client.lean",
        "OpenCTT/Examples/CellClient.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "client branch and cell-reuse proof",
        "explicit freeze statement for the client proof and public specification",
        "Cloud worker build and axiom report"
      ],
      "commit": "resources: prove and freeze caller-owned cell client"
    },
    {
      "id": "R2",
      "title": "Third representation replacement",
      "outcome": "A third queue representation with one local realisation proof is added after the client proof is frozen; replacement follows from common realisation through OpenCTT.Same without editing the client or proving a new pairwise simulation.",
      "dependsOn": [
        "C1"
      ],
      "consumes": [
        "CELL"
      ],
      "ownedPaths": [
        "OpenCTT/Resources/Third.lean",
        "OpenCTT/Examples/CellThird.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "independent local realisation proof for the third representation",
        "derived replacement theorem with an unchanged client proof",
        "Cloud worker build and axiom report"
      ],
      "commit": "resources: add third representation and derive replacement"
    },
    {
      "id": "L1",
      "title": "Restricted open linking and feedback obstruction",
      "outcome": "Composition is proved for a restricted class of feed-forward clients; two locally responsive components whose hidden feedback can loop are exhibited, and a sufficient progress condition for linking is stated before any general linking claim.",
      "dependsOn": [
        "R1"
      ],
      "consumes": [
        "CELL"
      ],
      "ownedPaths": [
        "OpenCTT/Linking/",
        "OpenCTT/Examples/Linking.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "restricted composition theorem",
        "hidden-feedback non-progress counterexample",
        "sufficient condition and Cloud worker axiom report"
      ],
      "commit": "linking: add restricted composition and feedback obstruction"
    },
    {
      "id": "W1",
      "title": "Shared queue concurrency experiment",
      "outcome": "Interference, invariant opening and restoration, and linearisation are modelled for a shared queue; any need for step-indexing and whether it appears in client proofs is documented in the module and validated by executable examples.",
      "dependsOn": [
        "R1",
        "C1"
      ],
      "consumes": [
        "CELL"
      ],
      "ownedPaths": [
        "OpenCTT/Concurrency/",
        "OpenCTT/Examples/Concurrency.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "shared-queue concurrency model and invariant/open-check proofs",
        "linearisation examples and step-indexing assessment",
        "Cloud worker build and axiom report"
      ],
      "commit": "concurrency: add shared queue experiment"
    },
    {
      "id": "X1",
      "title": "Programme integration and axiom audit",
      "outcome": "All programme modules are imported by the default OpenCTT target, the axiom audit covers every exported theorem, the README and research notes describe the programme deliverables and replay commands, and the whole project builds on a Cloud worker without sorryAx or unlisted axioms.",
      "dependsOn": [
        "I1",
        "F1",
        "R1",
        "N1",
        "C1",
        "R2",
        "L1",
        "W1"
      ],
      "ownedPaths": [
        "OpenCTT.lean",
        "OpenCTT/Tests/Axioms.lean",
        "README.md",
        "docs",
        "AGENTS.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "default lake build and bridge build on a Cloud worker",
        "complete #print axioms audit with no forbidden axioms",
        "replay commands and documentation links"
      ],
      "commit": "docs: wire research programme modules and audit"
    }
  ]
}
```

## Item sequence

`I1` and `F1` are the independent first wave. `R1` consumes the interactive API;
`C1`, `N1` and `L1` then proceed in parallel from the cell boundary, with `R2` following
the frozen client and `W1` following the resource server and client. `X1` is the final
integration and audit item.
