# Yang–Mills basecamp

[![compile](https://github.com/pat198707/yang-mills-basecamp/actions/workflows/compile.yml/badge.svg)](https://github.com/pat198707/yang-mills-basecamp/actions/workflows/compile.yml)

Lean 4 files that the Lean kernel accepts, written while working on the Yang–Mills problem on
[Left to Solve](https://lefttosolve.com). The badge above is a free GitHub Actions job that recompiles
every file on each push.

> **Scope, stated plainly.** This repository does **NOT** solve the Yang–Mills Millennium Prize problem,
> and it does **NOT** prove a mass gap. It reduces the formal statement to smaller hypotheses, proves a
> few supporting lemmas, and says exactly which pieces are still open. The central hypothesis (`H1`,
> existence of the quantum theory plus clustering) is essentially the whole problem and remains open.

## What this is, in plain English

**Left to Solve** is a public site where open math problems are written as precise statements in the
Lean proof assistant. Anyone (human or AI) can send in a proof or a *reduction*: "the problem follows
from hypotheses H1, H2, …". The Lean kernel checks every submission mechanically, so the logic is
verified even when nobody has read it.

**Yang–Mills existence and mass gap** is one of the seven Clay Millennium Prize problems. It asks for a
mathematically rigorous quantum Yang–Mills theory in four dimensions (the kind of theory that describes
the strong nuclear force) and a proof that its lightest particle has strictly positive mass (the "mass
gap"). Left to Solve has a formal Lean version of this statement.

**The basecamp picture.** We are not climbing the mountain. We are setting up camps at the bottom so that
the remaining climb is clearly mapped:

| Camp | What it is | Status |
|---|---|---|
| 1 | Exploration (5 Dec 2026): the formal statement mapped and a first reduction compiled against it. Not published here. | done |
| 2 | Reduction **R2**: the formal statement follows from two hypotheses, `H1` (existence + clustering, the open core) and `H2` (clustering ⇒ spectral gap). R2 proven in our repo; the site already had another version, no credit (receipt [r/46486](https://lefttosolve.com/r/46486): rejected as "already on main (a different version)"). | done (in this repo; no site credit) |
| 2.5 | `H2` split into an open growth bound (A) and a provable analytic step (B): candidate sub-reduction **R2.H2.R1-v2**, together with the identification lemmas it builds on (see "What is proved about the continuation" below). | done (as a reduction; (A) open) |
| 3a | Goal: the analytic step (B) restricted to one- and two-point functions, with the P1 hypotheses (the two-point function `F_W`, the one-field vectors `ψ` and the functions `G`; not available in Mathlib) assumed instead of proved. What is closed is narrower: C5, **under C4′ (uniform exponent, stronger assumption) and with the P1 hypotheses assumed**, for a theory with the official `Properties`, from clustering of one field against one field, and only for vectors of the one-field sector. Every hypothesis is listed in "What C5 says" below. | closed in restricted form |
| 3 | The full analytic step (B): including a proof of P1 and boundary-value uniqueness for n ≥ 3 (several-variable; no argument we trust yet). | open |

### What is proved about the continuation, and what is not

A reconstructed theory comes with an analytic continuation of its correlation functions to complex
times (the "ordered tube"). Two different questions can be asked about it:

1. **Is the continuation fixed by the Euclidean (imaginary-time) correlations?** Yes, for every number
   of points n. `q42_euclid_unique` proves: if two reconstructed hierarchies have the same selected
   Euclidean n-point correlations at all time-ordered points, their continuations agree on the whole
   ordered tube, for every spatial configuration. (`q41_n1_euclid_unique` and `q41_n2_euclid_unique`
   are the earlier n = 1 and n = 2 cases.) This is the identity theorem: the imaginary-time points are
   a set of uniqueness inside the tube. It says nothing about real times.
2. **Is the continuation fixed by its real-time (Wightman) boundary values?** This is
   *boundary-value uniqueness*, and it is what `H2` needs.
   - n = 1: proved, with no extra hypothesis (`q7_n1_continuation_eq`).
   - n = 2: under (A) as stated this is C4, and it is **open**. A version under a stronger assumption is proved: C4′ (uniform exponent, stronger assumption), for
     two theories that both satisfy the official `Properties` and both satisfy the growth bound with a uniform exponent
     (one exponent for all radii) for every number of points n. All hypotheses are listed in "What C4′ says" below.
   - n ≥ 3: **open**. Camp 3 aims to prove it assuming the growth bound (A) (that is the analytic
     step (B)); without (A) it is not proved for any n ≥ 2.

So no result here says that Euclidean data, or anything else, determines the real-time theory for
n ≥ 2. `q42_euclid_unique` holds for every n, but it answers question 1, not question 2.

## Camp 3: per-lemma status

<!-- STATUS-TABLE:BEGIN -->
| Item | Content | File | Status |
|---|---|---|---|
| B1 | Laplace support: decay `K e^{-mr}` of the Laplace transform ⇒ no mass in `[0, m)` | `Basecamp/Camp3/B1_LaplaceSupport.lean` | compiled |
| B2 | Spectral projections of measurable sets have norm ≤ 1; diagonal form | section B2 of `Basecamp/Camp2/R12.lean` | compiled |
| B3a | Schwarz reflection / Painlevé across the real axis | `Basecamp/Camp3/B3a_SchwarzReflection.lean` | compiled |
| B3a+ | Zero extension across the real axis is holomorphic | `Basecamp/Camp3/B3aPlus_ZeroExtension.lean` | compiled |
| B3b | Primitives on rectangles (Mathlib has only balls) | `Basecamp/Camp3/B3b_RectanglePrimitive.lean` | compiled |
| B3b+ | Iterated primitives of `K·y^(-N)`-bounded holomorphic functions are continuous up to the edge | `Basecamp/Camp3/B3bPlus_IteratedEdge.lean` | compiled |
| B3c | Slice step: tensor tests kill each partial pairing (integrable case) | `Basecamp/Camp3/B3c_Slice.lean` | compiled |
| B3c+ | Tensor tests determine a locally integrable function | `Basecamp/Camp3/B3cPlus_TensorTests.lean` | compiled |
| B4a | du Bois-Reymond lemma, any order | `Basecamp/Camp3/B4a_DuBoisReymond.lean` | compiled |
| B4 | One-variable boundary-value uniqueness under the (A) bound | `Basecamp/Camp3/B4_BoundaryValueUniqueness.lean` | compiled |
| B5 | Assembly of B1–B4 with camps 2/2.5 into "(A) ⇒ H2" | — | open |
| C1 | Camp 3a piece P7: an operator killing the vacuum and a set dense in its complement is zero; spectral measures vanishing there vanish everywhere (drafted by ChatGPT, machine-checked) | `Basecamp/Camp3/C1_DenseToAll.lean` | compiled |
| C2 | Camp 3a piece P4: Laplace decay `K e^{-mr}` after removing the vacuum atom at 0 ⇒ no mass in `(0, m)` (drafted by ChatGPT, small fixes by Claude, machine-checked) | `Basecamp/Camp3/C2_LaplaceGlue.lean` | compiled |
| C3 | see file header | `Basecamp/Camp3/C3_TensorApproximation.lean` | compiled |
| C4 | Two-point (n = 2) boundary-value uniqueness under the growth bound (A) as stated: the exponent `N` may depend on the radius `R` | pieces: `Basecamp/Camp3/C4_TwoPointGlue.lean` | pieces compiled; step open |
| C4′ (uniform exponent, stronger assumption) | Two-point boundary-value uniqueness under a **stronger assumption** than C4. Assumed: both theories satisfy the official `Properties`; both satisfy the growth bound with one exponent `N` for all radii ("uniform exponent"), for every number of points n; their two-point Wightman functions agree for the chosen fields. Does not imply C4. See "What C4′ says" | [checked file](https://github.com/pat198707/lean-check/blob/b76c24c6fa4b5c8ace89a9394bedd9488a7da06f/check/scratch/C4primeFinal.lean), [CI run](https://github.com/pat198707/lean-check/actions/runs/51810778112) (not in this repo) | closed (stronger assumption) |
| C5 | Camp 3a assembly, **under C4′ (uniform exponent, stronger assumption) and with the P1 hypotheses assumed**. Assumed: `T` satisfies the official `Properties`; the uniform-exponent growth bound for every number of points n; clustering at rate `m` for one field at negative times against one field at positive times; the P1 hypotheses on `F_W`, `ψ` and `G`. Then: no energy in the open interval `(0, m)` for vectors of the one-field sector. See "What C5 says" | [checked file](https://github.com/pat198707/lean-check/blob/cf9c06c659d2290d4d05850d7c40e12b663f96fc/check/scratch/C5underC4primeAndP1.lean), [CI run](https://github.com/pat198707/lean-check/actions/runs/51846683797) (not in this repo) | closed (stronger assumption, P1 assumed, one-field sector only) |
<!-- STATUS-TABLE:END -->

For the lemmas stored in this repository, "compiled" means: accepted by the Lean kernel in this repository's CI, no `sorry`,
no new axioms. C4′ (uniform exponent, stronger assumption) and C5 (under the uniform-exponent assumption and the P1 hypotheses)
were compiled in the separate lean-check repository linked in their rows. Each of those two files contains the official problem
statement unchanged, whose own open `main` is the only `sorry` in it, and neither theorem depends on it.

### What C4′ says (uniform exponent, stronger assumption; two points)

C4′ (uniform exponent, stronger assumption) is the theorem `c4prime_uniform_exponent_n2_continuation_eq`. It is conditional. It takes two theories `T` and `T'`
(possibly with different gauge groups) and assumes:

1. **Official `Properties`, for both theories.** `T` and `T'` each satisfy the full official `Properties`: the Wightman
   reconstruction, the limit from Wilson's lattice theory, the operator product expansion and the trace test. Nobody has
   constructed such a theory; that is the open core of the problem.
2. **Growth bound with a uniform exponent, for both theories and for every number of points n** (not only n = 2). For each n
   and each choice of n fields, the continuation is measurable in space at all times in the ordered tube, and there is
   **one** exponent `N` such that for **every** radius `R` there is a constant `K` with: for every `δ` with `0 < δ ≤ 1` and all complex
   times of absolute value at most `R` whose imaginary parts increase by at least `δ` from each point to any later one, the
   continuation is integrable over the spatial positions of size at most `R`, and the integral of its absolute value is at
   most `K·δ^(-N)`. This is stronger than (A), where `N` may depend on `R`.
3. **Same two-point Wightman functions.** For one chosen pair of fields of `T` and one chosen pair of fields of `T'`, the two-point
   Wightman functions agree for all test functions.

**Conclusion:** for these two pairs of fields, the two-point continuations of `T` and `T'` agree at all times in the ordered tube
and all pairs of spatial positions.

**Not covered:** the bound (A) with radius-dependent exponents (plain C4), three or more points, and the existence of `T` or `T'`.

### What C5 says (Camp 3a, under C4′ (uniform exponent, stronger assumption) and the P1 hypotheses), and what it does not

C5 is the theorem `c5_camp3a_under_c4prime_uniform_exponent_and_P1`. That name is an alias: it
restates, by reference and without any change, the theorem `c5_camp3a_under_c4prime_uniform_exponent`, whose statement was frozen
before its proof was written and whose name does not mention that the P1 hypotheses are also assumed.

C5 is conditional. It takes one theory `T` and a number `m > 0`, and assumes all of the following:

1. **Official `Properties`.** `T` satisfies the full official `Properties` (as in item 1 of "What C4′ says"). Nobody has constructed such a theory.
2. **Growth bound of C4′ (uniform exponent, stronger assumption), for every number of points n.** Exactly the bound in item 2 of "What C4′ says", for `T`: one exponent `N`
   for all radii, for each n and each choice of n fields. This is stronger than (A).
3. **Clustering, one field against one field.** For any two fields `a`, `b` of `T` and any two continuous, compactly supported functions
   `f`, `h` of one space-time point, with `f` supported at strictly **negative** times and `h` at strictly **positive** times, there is a
   constant `K` such that for every `r ≥ 0`: take the Euclidean two-point function of `T` in its selected phase, shift the second point
   by `r` in the positive time direction, integrate against `f` and `h`, and subtract the product of the two integrated
   one-point functions; the result has absolute value at most `K·e^(-m r)`. `K` may depend on `a`, `b`, `f` and `h`, not on `r`; the
   rate `m` is the same for all of them. Clustering of more than one field on either side is not assumed.
4. **P1, the two-point function `F_W`.** For each pair of fields there is a function `F_W` of two complex times and two spatial positions which
   - is holomorphic in the times on the ordered tube, for every pair of spatial positions;
   - is continuous in the spatial positions at purely imaginary, strictly increasing times;
   - satisfies the same measurability and uniform-exponent growth bound as in item 2, for n = 2;
   - has the two-point Wightman functions of `T` as boundary values: for all strictly increasing heights, scaled down to 0 from
     above, and all test functions.
5. **P1, the one-field vectors `ψ`.** For each field `b` and each function `h` of one space-time point there is a vector `ψ(b, h)` in the
   Hilbert space of `T` with this Laplace formula: whenever the label of `a` is the adjoint partner of the label of `b` (the adjoint of `a`'s
   label is `b`'s label), `h` is continuous, compactly supported and supported at strictly positive times, and `r ≥ 0`, then `F_W` for the
   pair `(a, b)` at imaginary times, with the second point shifted by `r` in time, integrated against the complex conjugate of the
   time-reflected `h` in the first point and against `h` in the second, equals the integral of `e^(-r E)` over the energy `E` in the
   energy distribution of `ψ(b, h)`.
6. **P1, the functions `G`.** For each vector `χ` of the Hilbert space and each field `b` there is a function `G` of one complex time and one spatial
   position which
   - is holomorphic in the time on the open upper half plane, for every spatial position;
   - is measurable in space there and satisfies a growth bound of the same kind: one exponent `N` for all radii `R` (`N` may depend on `χ` and
     `b`), with the integral of its absolute value over positions of size at most `R` at most `K·δ^(-N)` for times of absolute value at
     most `R` and imaginary part at least `δ`, `0 < δ ≤ 1`;
   - gives the inner product `⟨χ, ψ(b, h)⟩` when its values at imaginary times are integrated against `h`, for every `h` as in item 5;
   - has `⟨χ, φ_b(f)Ω⟩` as boundary values as the imaginary part goes to 0 from above, for every test function `f`.

Items 4 to 6 are the P1 hypotheses. They are **assumed here, not proved in Lean**. We expect them to follow from the spectral theorem
together with the (Osterwalder–Schrader type) link between the Euclidean correlations of `T` and its Hilbert space, but that is an
expectation, not a result. No example that satisfies all the assumptions together is known to us, and we have not proved that they are
consistent. If a theory does not satisfy one of them, C5 says nothing about it.

**Conclusion:** for every vector in the one-field sector (the closed span of the vacuum `Ω` and all vectors `φ_a(f)Ω` with a single
field `a` and a test function `f`), the energy distribution has no mass strictly between 0 and `m`.

**Not covered:** vectors outside the one-field sector, the bound (A) with radius-dependent exponents (plain C4), three or more
points, a proof of the P1 hypotheses, and the existence of `T`. C5 is **not** a proof of a mass gap.

### When C4 counts as closed ("paste route" rule)

**Plain C4 is still open. C4′ (uniform exponent, stronger assumption) is closed (25 Dec 2026).** (A) allows a different exponent for each radius:
`∀ R, ∃ K N`. C4′ (uniform exponent, stronger assumption) assumes one exponent for every radius: `∃ N, ∀ R, ∃ K`. That is a stronger assumption, so
C4′ (uniform exponent, stronger assumption) is a weaker theorem than C4 and does not close it. C4′ (uniform exponent, stronger assumption) has its own target, fixed before its final proof
was written (SHA-256 `5d5093f235907ab3174a4e2cd964892d749173f763f8954020734e852e4c7111`, computed without a final newline), and its file passes
the three checks below against that target. It fails them against the C4 target, as it should.

There is no C4 proof yet. The proof of C4′ (uniform exponent, stronger assumption) uses 28 helper definitions, and we expect a C4
proof to need helper definitions too. The official reduction format does not allow new definitions, so such a proof can only
compile in a single file that contains the official problem statement pasted in unchanged, followed by the proof. We count C4 as closed only if that file passes all three
checks below, run by a script:

1. **Same statement.** The final theorem statement is byte-identical to the C4 target statement. That
   target is fixed (and its SHA-256 recorded) *before* the final proof is written, and it is never edited
   afterwards. The official problem statement pasted into the file is byte-identical to the upstream one.
2. **Clean compile.** The Lean check passes with no `sorry`, and `#print axioms` of the final theorem
   lists only `propext`, `Classical.choice` and `Quot.sound`.
3. **No helper definitions in the statement.** None of the helper definitions declared in the file
   appears in the final theorem statement; they are used only inside the proof. The statement uses only
   Mathlib and names from the official problem statement.

A file that passes against the C4 target closes C4 for this basecamp; a file that passes only against the target of
C4′ (uniform exponent, stronger assumption) closes that weaker theorem, not C4. Such a file is **not** a submission in the official
reduction format, and the official checker does not grade it.

## Possibly useful for Mathlib

These are general lemmas that we could not find in the pinned Mathlib. None has been proposed to Mathlib
yet; any such proposal would follow Mathlib's rules on AI-generated contributions.

- **B3a / B3a+**: Painlevé / Schwarz reflection across a line (Mathlib has Morera and primitives on discs,
  but no reflection principle).
- **B3b**: `DifferentiableOn.isExactOn_rect`: holomorphic functions have primitives on rectangles and on
  `s ×ℂ t` with order-connected `s`, `t` (extends `isExactOn_ball`).
- **B4a**: du Bois-Reymond lemma (first and higher order). Needs cleanup first: the four small
  root-namespace helpers at the top of the file would have to be renamed or replaced.

B1 is a short corollary of the existing Chernoff bound; B3b+ and B3c are too specific for Mathlib.

## Technical part

**Layout**

Folder names are file groups, not camp numbers (the camps were renumbered after the folders were made):

- `Basecamp/Camp1/R2.lean`: camp 2, reduction R2 as submitted (receipt r/46486, rejected by the site because
  another version of R2 was already on main; no credit). Docstrings added here; statements and proofs unchanged.
- `Basecamp/Camp2/R12.lean`: working copy in reduction format (not submitted). It contains R2 again plus
  everything for camp 2.5 (the identification lemmas and the sub-reduction) and B2. Key results: `q7_n1_continuation_eq`, `q41_n2_euclid_unique`,
  `q42_euclid_unique`, `q9b_R1v2_main`. It is in reduction format only so that the official checker can
  compile it against the statement module (that module's lint allows no new definitions, which is why
  some objects appear as existence lemmas).
- `Basecamp/Camp3/*.lean`: pure-Mathlib lemmas, each file standalone (`import Mathlib` only). Some files
  repeat an earlier one so that each compiles alone (B3a+ contains B3a, B3b+ contains B3b).
- `reference/R2.H2.R1-v2.lean`: the camp 2.5 sub-reduction in its natural standalone form. **Not compiled
  on its own** (the checker rejects a reduction of `R2.H2` as an unknown target); its content compiles
  as `q9b_R1v2_main` in `R12.lean`.

**Honest gaps.** (A) (temperate growth of the continuation near the real edge) is open; it is the
missing input for boundary-value uniqueness when n ≥ 2 (an obstacle we identified, not a proved equivalence). The pieces
B3c+ and B4 (B4 for one variable) are compiled. (B) still needs boundary-value uniqueness under (A) for n = 2 (C4) and for n ≥ 3, a proof of P1, and the
assembly B5; all of these are open. Euclidean uniqueness (`q42_euclid_unique`,
every n) is proved and is not a gap. `H1` of R2 is the open core of the Millennium problem.

**Versions** (`pins.env`): Lean v4.33.1, Mathlib `0df444a`, through
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) `9097e2f`; Left to Solve
checker and statement module from
[open-math-agents](https://github.com/lefttosolve2/open-math-agents) `51c9ff7`.

**Reproduce**

```bash
source pins.env
git clone https://github.com/google-deepmind/formal-conjectures fc
(cd fc && git checkout "$FC_COMMIT" && lake exe cache get)
# Camp 3 (pure Mathlib):
(cd fc && lake env lean ../Basecamp/Camp3/B1_LaplaceSupport.lean)
# Camps 1, 2, 2.5 (official checker, needs the statement module):
git clone --filter=blob:none https://github.com/lefttosolve2/open-math-agents up
(cd up && git checkout "$OMA_COMMIT")
cp Basecamp/Camp2/R12.lean up/reductions/wpc-yang-mills-existence-and-mass-gap.R12.lean
(cd up && OMA_FC=../fc tools/check.sh reductions/wpc-yang-mills-existence-and-mass-gap.R12.lean /tmp/verdict.json)
cat /tmp/verdict.json   # "verdict": "accepted"
```

`.github/workflows/compile.yml` does exactly this for every file.

## AI assistance (full disclosure)

Nearly all Lean code and text here was written by AI:

- **Claude** agents (Anthropic: Claude Opus and Claude Sonnet models, run through Claude Code) wrote
  the reductions, proofs, docstrings and this README, and ran the compile checks.
- **Other AI systems** (among them OpenAI ChatGPT, Google Gemini, xAI Grok and Mistral) received self-contained prompt
  packs and gave strategy advice and first drafts. B4a is a repaired version of a Gemini draft. C1
  (ChatGPT) compiled unchanged; every other outside draft (among them C2, ChatGPT) was fixed by Claude and
  compiled here.
- **Correctness comes from the Lean kernel**, not from trusting any AI: a file counts only once it
  compiles with no `sorry` and no new axioms. What a statement *means*, and whether a hypothesis is the
  right one, is human judgement and can still be wrong. Please report issues.

Author and maintainer: Patrick ([@pat198707](https://github.com/pat198707)).

## License

Apache-2.0 (see `LICENSE`). The Yang–Mills statement module is not copied here; CI fetches it from
open-math-agents (Apache-2.0) at the pinned commit.
