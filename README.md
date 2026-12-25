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
| 3a | The analytic step (B) for n ≤ 2 points, with the Wightman continuation F_W (P1, not yet available in Mathlib) taken as an explicit, named hypothesis. Built from the camp-3 lemmas in the table below. | in progress |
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
   - n = 2: the route is mapped and partly in Lean under a growth bound; the missing analytic pieces
     are the camp 3 lemmas below. Proved under the stronger uniform-exponent bound (C4′ below); under (A) as
     stated (C4) it is not finished.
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
| C4′ | The same two-point conclusion under a **stronger assumption**: one exponent `N` for all radii ("uniform exponent"). Does not imply C4 | [checked file](https://github.com/pat198707/lean-check/blob/b76c24c6fa4b5c8ace89a9394bedd9488a7da06f/check/scratch/C4primeFinal.lean), [CI run](https://github.com/pat198707/lean-check/actions/runs/51810778112) (not in this repo) | closed (stronger assumption) |
| C5 | Camp 3a assembly from C1–C3 and C4′, so any result will hold only under C4′ (uniform exponent) | pieces: `Basecamp/Camp3/C5_Camp3a.lean` | pieces compiled; step open |
<!-- STATUS-TABLE:END -->

"compiled" means: accepted by the Lean kernel in this repository's CI, no `sorry`, no new axioms. C4′ was compiled in
the separate lean-check repository linked in its row; its file contains the official problem statement unchanged,
whose own open `main` is the only `sorry` in it, and the C4′ theorem does not depend on it.

### When C4 counts as closed ("paste route" rule)

**Plain C4 is still open; C4′ is closed (25 Dec 2026).** (A) allows a different exponent for each radius:
`∀ R, ∃ K N`. C4′ assumes one exponent for every radius: `∃ N, ∀ R, ∃ K`. That is a stronger assumption, so
C4′ is a weaker theorem than C4 and does not close it. C4′ has its own target, fixed before its final proof
was written (SHA-256 `5d5093f235907ab3174a4e2cd964892d749173f763f8954020734e852e4c7111`), and its file passes
the three checks below against that target. It fails them against the C4 target, as it should.

The final C4 proof needs about 27 helper definitions. The official reduction format does not allow new
definitions, so the proof can only compile in a single file that contains the official problem statement
pasted in unchanged, followed by the proof. We count C4 as closed only if that file passes all three
checks below, run by a script:

1. **Same statement.** The final theorem statement is byte-identical to the C4 target statement. That
   target is fixed (and its SHA-256 recorded) *before* the final proof is written, and it is never edited
   afterwards. The official problem statement pasted into the file is byte-identical to the upstream one.
2. **Clean compile.** The Lean check passes with no `sorry`, and `#print axioms` of the final theorem
   lists only `propext`, `Classical.choice` and `Quot.sound`.
3. **No helper definitions in the statement.** None of the helper definitions declared in the file
   appears in the final theorem statement; they are used only inside the proof. The statement uses only
   Mathlib and names from the official problem statement.

A file that passes is a closed C4 step for this basecamp. It is **not** a submission in the official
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
missing input for boundary-value uniqueness when n ≥ 2 (an obstacle we identified, not a proved equivalence). (B) still needs B3c+, B4 and B5; B4 and B5 are where
boundary-value uniqueness for n ≥ 2 (under (A)) gets proved. Euclidean uniqueness (`q42_euclid_unique`,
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
