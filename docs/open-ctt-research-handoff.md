# Open CTT — one type theory, many languages of realisers

**Research and implementation handoff · Scidonia · 30 December 2026**

**Proposed home** — `scidonia/open-ctt` for the generic Lean theory. Continue the C, Zig and LLVM experiment in `scidonia/spec-transport`. This document complements `scidonia-spec-transport-handoff.md`, particularly sections 4, 5 and 7.

**Current record** — Current deliverables, main statements, replay commands and pins are recorded in [programme notes](programme-notes.md) and summarised in the [README](../README.md). The research brief below is kept for its original framing; the section 4 coverage result is updated with the current theorem.

## 1. What are we trying to find out?

Suppose we have proved a C procedure correct. An LLM writes a Zig procedure with different control flow and a compiler produces two quite different pieces of LLVM. Why should the proofs obtained by going round this diagram agree?

One answer is to prove that the translations of specifications commute. We are already pursuing that in `spec-transport`. Here we will try a second answer. Perhaps the programs are simply different inhabitants of a single equivalence class at a type. We should then be able to explain precisely which coherence laws follow from equality and which require additional facts about the languages.

**The first result we want** is a Lean theorem saying exactly when every equality between C and LLVM procedures at a given type factors through a Zig procedure. Prove it for arbitrary languages. Give a finite counterexample when the condition fails. Then use the same three native models, procedures and client as the transport experiment.

**The longer-term test** is to add a fourth operational semantics without changing a single old judgement or reproving a pairwise translation theorem for each existing language. A new interpretation may realise very few behaviours and still qualify.

## 2. Run the two experiments together

```mermaid
flowchart TD
    A["Abstract resource specification A"]
    C["SeaLean contract"]
    Z["Zigolean contract"]
    L["lean-llvm contract"]
    A -->|"Interpret in C"| C
    A -->|"Interpret in Zig"| Z
    A -->|"Interpret in LLVM"| L
    C -->|"Existing direct transport"| L
    C -->|"Transport via Zig"| Z
    Z -->|"Lower the contract"| L
```

| Home | Responsibility |
|---|---|
| `open-ctt` | Define realisation, equality, support, conservative extension and the generic factorisation theorems. Keep the core independent of any particular operational semantics. |
| [imperative-ctt](https://github.com/scidonia/imperative-ctt) | Provide the first nontrivial model and the existing results about resource PERs, locality and factorisation. |
| [spec-transport](https://github.com/scidonia/spec-transport) | Import the generic theory. Connect the language adapters, independent edge translations, candidate certificates and client. Keep one copy of each kernel and each proof of native correctness. |
| [SeaLean](https://github.com/scidonia/sealean), [Zigolean](https://github.com/scidonia/zigolean), [lean-llvm](https://github.com/scidonia/lean-llvm) | Own execution, safety, representation, frame and adequacy lemmas specific to one language. |

The project owner authorises changes across these repositories for coherence laws. Put reusable facts upstream. Pin the revisions in the integration build. Keep the dependency graph acyclic. Put the bridge to `imperative-ctt` in a separate integration target so the core can build alone.

Start from the [existing factorisation proof](https://github.com/scidonia/imperative-ctt/blob/1c8a8999af5b8914c389d64ee2dfa59ddf3f9e1a/ImperativeCTT/Comparison/Factorisation.lean). In that model, `procEq_iff_exists_common_realises` identifies procedure equality with realisation of a common function between quotients of admitted states. `exists_unique_common_realises_of_procEq` supplies pointwise uniqueness. Recover both results through the new interface and prove agreement with the old `ProcEq` in both directions. The three other languages each need their own operational justification.

## 3. Start with one type

Fix a type $A$, a domain $D$ of legal calls and the observations available to a client. Choose a language-independent carrier $V_A$ of abstract behaviours. Use a quotient if necessary so equality in $V_A$ is exactly the equality we intend to observe. Some elements may have no implementation in any of our languages.

For each language $L$ give a relation $p\Vdash_L a:A$ between its programs and $a\in V_A$. Require

$$
p\Vdash_L a:A\ \land\ p\Vdash_L b:A\quad\Longrightarrow\quad a=b.
$$

A program may have no realisation at this type. It may have many other types. Two quite different programs can realise the same $a$.

The following is a suggested Lean interface for the first file. Treat it as a design sketch. Start with a single carrier and add a universe of type codes only when dependent families require it.

```lean
structure Model (V : Type) where
  Prog : Type
  realises : Prog → V → Prop
  unique : ∀ {p a b}, realises p a → realises p b → a = b

def Same {V : Type} (L M : Model V) (p : L.Prog) (q : M.Prog) : Prop :=
  ∃ a, L.realises p a ∧ M.realises q a

def Supports {V : Type} (L : Model V) (a : V) : Prop :=
  ∃ p, L.realises p a
```

Quantify over models directly. Avoid a closed enumeration of supported languages. When a single carrier of programs is useful, take the dependent sum of the program types tagged by their language.

Write $R_{LM}(p,q)$ for `Same L M p q`. Prove symmetry by exchanging the witnesses and transitivity by uniqueness of the behaviour of the middle program. This gives a partial equivalence relation (PER) on tagged programs. Its domain at $L$ is precisely the set of programs realising some behaviour. The quotient of that domain embeds into $V_A$, with image exactly the support of $L$.

**First negative control.** Give the middle program two different behaviours and show how transitivity fails. A weak postcondition allowing both zero and one cannot play the role of a unique realised value. Keep satisfaction of such contracts as a separate judgement.

## 4. Prove the exact coverage theorem

Let $S_L=\{a\in V_A\mid\exists p.\ p\Vdash_L a:A\}$. Define relational composition by existence of an actual intermediate program. For any three languages prove

$$
(R_{CZ}\mathbin{;}R_{ZL})(p,r)
\iff
\exists a.\ p\Vdash_C a:A\ \land\ r\Vdash_L a:A\ \land\ a\in S_Z.
$$

Here $L$ denotes LLVM. The key corollary is

$$
\boxed{R_{CL}=R_{CZ}\mathbin{;}R_{ZL}
\quad\Longleftrightarrow\quad S_C\cap S_L\subseteq S_Z.}
$$

For necessity, choose endpoint programs realising a shared behaviour. Factor their equality and use uniqueness to force the Zig witness to realise that behaviour. For sufficiency, coverage supplies the intermediate program. State the theorem pointwise in Lean so no equality of proof terms is needed.

This separates three questions we can answer independently.

| Question | Sufficient evidence |
|---|---|
| Do two validated outputs from the same source agree? | Symmetry and transitivity of `Same` on the three established edges. |
| Can every endpoint equality at $A$ be routed through Zig? | The support inclusion above. |
| Can we actually generate the Zig witness? | An effective construction or a successful search with a checked certificate. |

Use a two-element carrier with behaviours `keep` and `clear`. Let C and LLVM implement both and the middle language implement only `keep`. Prove that the endpoint `clear` implementations agree, no middle witness exists, and all completed triangles still commute. Extend the middle language with `clear` and prove factorisation. Distinguish this extension of an existing language from adding a fresh language tag.

**Finite check performed for this handoff.** With two program slots per language and each slot assigned no behaviour, keep or clear, a Python enumeration checked all $9^3=729$ triples of models. In every case the composite relation was included in the direct relation, with equality exactly when the support condition held. The general Lean proof is `OpenCTT.sameComp_eq_iff_supportCoverage` in `OpenCTT/Core/Support.lean`; the surrounding coverage results and current programme record are in [programme notes](programme-notes.md).

### What can the compiler buy us?

Define $L\preceq_A M$ by $S_L\subseteq S_M$. Prove reflexivity and transitivity. A total compiler on admitted $L$ programs which preserves the realised behaviour gives this inclusion constructively. For a partial compiler, prove the result on the image of its successful source domain. A validator supplies individual witnesses. Failure to find a witness proves no impossibility result.

If the compiler only establishes directed refinement, keep the directed judgement. Derive equality only with a separate argument, for example when totality holds and the allowed public result is unique. The [CompCert semantic preservation statement](https://compcert.org/man/manual001.html) is useful for distinguishing successful compilation, permitted refinement and total coverage.

## 5. What must a language supply?

For the first imperative fragment take total, deterministic public behaviour. Write $\widehat P$ for admitted input resource states modulo input equality and $\widehat Q$ for admitted outcomes modulo output equality. Outcomes include the return value and the observable final resources. Begin with

$$
V_A=\{f:\widehat P\to\widehat Q\mid \mathrm{Spec}_A(f)\}.
$$

An adapter supplies a native semantics, an entry relation $E_L(x,s)$ and an outcome relation $O_L(x,s,y,o)$. Here $s$ is the initial concrete state, $o$ the concrete outcome, and $x,y$ the corresponding abstract input and output. Keeping $s$ allows us to talk about the unchanged part of the heap.

A proof of $p\Vdash_L f:A$ must show, for every $x$ and every $s$ representing it, that all maximal executions terminate normally, the program is safe, and each concrete outcome represents $f(x)$ with the required frame preserved. Require a normal execution to exist. Discharge locality under all permitted disjoint frame extensions.

Prove the following independently of any proposed implementation.

1. **Input coverage.** For every advertised $x$, construct a representing state. If the language cannot do this, expose a smaller named domain and restrict all comparisons to it. Never silently change the original type.
2. **Observations.** For fixed represented starts and outcomes, public decoding is single-valued modulo the chosen equality. Prove realisation uniqueness from coverage, existence of a result and this decoding lemma.
3. **Resources.** Explain how ownership, aliases, lifetimes, initialisation and preserved memory appear in the model. Prove that the result can initialise the next call. If the client observes pointer identity, include it in the type.
4. **Native adequacy.** Derive the abstract judgement from the native execution theorem. Prove the converse wherever claiming exact agreement with a pre-existing native equality. Otherwise label the direction established.

Input coverage concerns states. Support concerns whole functions on those states. A model can represent every possible input and still implement only one function. A new language may implement some interfaces and decline others.

## 6. Make openness a testable claim

Fix the carriers, equality, domains and old interpretations. Let $J$ be a collection of languages and $J'$ its extension. For the canonical inclusion $\iota$ of old tagged programs prove

$$
R^{J'}_A(\iota p,\iota q)\iff R^J_A(p,q).
$$

Prove preservation and reflection of old membership too. The global set of realised behaviours may grow. This first theorem establishes conservativity for the fixed semantic judgements. A claim about all derivations in a dependent type theory requires more work.

**Test the trap at function types.** Suppose the old languages can produce only the Boolean value `false`. An identity function and a constant-false function agree on every currently producible input. Add a language producing `true` and that test now distinguishes them. Formalise this counterexample. In the first design, interpret function equality on the fixed abstract input domain from the outset. Explain how an old implementation establishes behaviour on any required inputs. If it cannot, restrict its interface explicitly. Explore quantification over future language extensions as a second design only if needed.

**First dependent family.** Let $B(k)$ be ownership of a readable prefix of length $k$ at the returned destination. Show that equal procedures, applied to equal inputs, establish the same abstract index and related resources for $B(k)$. Give one client proof using the abstract interface. Then state and prove the restricted substitution law

$$
I_L(B[t/x])\simeq I_L(B)[I_L(t)/x]
$$

for the supported family and well-typed indices with a defined interpretation. Use an explicit relation between concrete representations when their layouts differ. Rewriting an abstract natural number alone leaves the resource obligation open.

## 7. Connect to specification transport

Let $I_L$ interpret abstract specifications in language $L$. Let $T_{LM}$ be the independently defined translation for an edge of the graph. On the common domain $D$, prove

$$
T_{LM}(I_L(A))\simeq_D I_M(A).
$$

Define $\simeq_D$ by equivalent admitted calls and equivalent permitted public outcomes, including frame obligations. Establish it for arbitrary represented starts. Prove transport respects this equivalence wherever composed, including compatibility of the edge domains. Then derive

$$
\begin{aligned}
T_{ZL}(T_{CZ}(I_C(A)))
&\simeq_D T_{ZL}(I_Z(A))\\
&\simeq_D I_L(A)\\
&\simeq_D T_{CL}(I_C(A)).
\end{aligned}
$$

This is a theorem about **specifications**. It can hold even when the middle language has no implementation. Conversely, observing two equal programs does not establish agreement on all legal calls and permitted outcomes of the translated contracts. Prove the transport law independently of the support theorem.

Keep the direct translation in `spec-transport` independently defined. Defining it by going through the common interpretation would make the experiment circular. Retain the separate proofs about memory placement and about the exact generated artefacts. A shared PER cannot justify an incorrect parser, a mismatched ABI or a lost LLVM side condition.

## 8. The joint experiment

Reuse `packNonzero` and the domain from section 5 of the companion handoff. Fix disjoint live allocations, initialised buffers, sufficient destination capacity, representable lengths and the shared layout restrictions. Include the empty case. Let $G$ be any extensional byte sequence transformer with $|G(x)|\le |x|$. Define

$$
F_G(x,d)=(k,x,G(x)\mathbin{+\!+}\operatorname{drop}(k,d)),
\qquad k=|G(x)|.
$$

The result contains the returned length, preserved source and entire final destination. Preserve the unrelated frame separately. Use the broad type of these transformations for support comparisons. Use the specific behaviour with $G$ filtering out zero bytes for validation.

1. Prove the three interpretation laws for the family of contracts indexed by $G$. Derive the existing `pack_paths_agree` goal, comparing the assumptions with the direct proof.
2. Import the C, Zig and two LLVM implementation certificates as they become available. Prove `pack_candidates_agree` via the heterogeneous PER. Record each missing certificate. A theorem conditional on those certificates remains conditional.
3. For $x=[7,0,9]$ and $d=[40,41,42,43]$, require the result $(2,[7,0,9],[7,9,42,43])$. Reverse the prefix. The count and sum still agree. The new implementation must fail the ordered observation.
4. Instantiate the same verified `sumBytesFunction` client on both LLVM outputs. Reuse its proof for a two-at-a-time compactor with an odd-length tail. Freeze the type, public observations, native adapters and client before generating that variant.
5. Add a small fourth operational language, for example a bytecode loop with a single instruction for conditional copying. Define its execution independently of $G$. Prove one realisation and obtain its equalities with the old implementations through the generic theorem. Report every change to old definitions or proofs.

A single successful kernel witnesses one point of support. To claim general coverage, exhibit a construction for the whole family claimed or restrict the theorem to a precisely stated subfamily.

## 9. Order of work and criteria for completion

| Deliverable | Evidence to return |
|---|---|
| 1. `Core/Realisation.lean` and `Core/Support.lean` | PER, quotient image, exact factorisation theorem, support preorder, compiler corollary and the two-behaviour counterexample. No dependency on the language builds. |
| 2. `Core/Extension.lean` and `Examples/Booleans.lean` | Conservative extension of old semantic judgements and the higher-order counterexample. |
| 3. Imperative bridge | Recover `ProcEq` at the pinned model, including its empty-domain result. Require inhabited domains for empirical demonstrations. |
| 4. Transport comparison | Three independent interpretation laws, their congruence premises, the generic triangle and a list of any extra hypotheses compared with the direct proof. |
| 5. Dependent client and fourth language | One prefix-family substitution result, unchanged client, new realiser, negative controls and a comparison of proof effort. |

Work on deliverables 1–3 can proceed while the native proofs are being built. Begin with the exact factorisation theorem and its failing example. Defer a general universe, concurrency, exceptions and unrestricted higher-order functions until the experiment identifies a concrete need.

Provide a clean Lean replay command, exact revisions, exported theorem statements and an axiom audit. Separate closed results, conditional results and conjectures. Record lines of shared proof changed, per-language proof effort, agent retries and checking time under the same change request for each approach. A theorem proved by weakening the observation or shrinking the domain belongs in a separate comparison.

**Decision after the experiment.** Does a new language require just one operational interpretation for the common fragment? Which pairwise obligations survive because the caller cares about concrete resources? If the common interpretation saves work on the fourth language and the dependent client, expand it. If the hard work remains in each pair of memory models, retain the explicit graph and describe exactly where the shared theory helps.

