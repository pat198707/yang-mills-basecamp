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
| 1 | Reduction **R2**: the formal statement follows from two hypotheses, `H1` (existence + clustering, the open core) and `H2` (clustering ⇒ spectral gap). Submitted to Left to Solve, receipt [r/46486](https://lefttosolve.com/r/46486). | done |
| 2 | Identification lemmas: the analytic continuation of a reconstructed theory is fixed by its Wightman data (n = 1) and by its Euclidean correlations (n ≤ 2, and in fact every n). | done |
| 2.5 | Candidate sub-reduction **R2.H2.R1-v2**: `H2` follows from a growth bound (A) on the continuation plus an analytic step (B). (A) is open. | done (as a reduction; (A) open) |
| 3 | Prove the analytic step (B) from general analysis lemmas. | in progress (table below) |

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
| B3c+ | Tensor tests determine a locally integrable function | — | in progress |
| B4a | du Bois-Reymond lemma, any order | `Basecamp/Camp3/B4a_DuBoisReymond.lean` | compiled |
| B4 | One-variable boundary-value uniqueness under the (A) bound | — | open |
| B5 | Assembly of B1–B4 with camps 2/2.5 into "(A) ⇒ H2" | — | open |
<!-- STATUS-TABLE:END -->

"compiled" means: accepted by the Lean kernel in this repository's CI, no `sorry`, no new axioms.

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

- `Basecamp/Camp1/R2.lean`: reduction R2 as submitted (receipt r/46486). Docstrings added here;
  statements and proofs unchanged.
- `Basecamp/Camp2/R12.lean`: working copy in reduction format (not submitted). It contains R2 again plus
  everything for camps 2 and 2.5 and B2. Key results: `q7_n1_continuation_eq`, `q41_n2_euclid_unique`,
  `q42_euclid_unique`, `q9b_R1v2_main`. It is in reduction format only so that the official checker can
  compile it against the statement module (that module's lint allows no new definitions, which is why
  some objects appear as existence lemmas).
- `Basecamp/Camp3/*.lean`: pure-Mathlib lemmas, each file standalone (`import Mathlib` only). Some files
  repeat an earlier one so that each compiles alone (B3a+ contains B3a, B3b+ contains B3b).
- `reference/R2.H2.R1-v2.lean`: the camp 2.5 sub-reduction in its natural standalone form. **Not compiled
  on its own** (the checker rejects a reduction of `R2.H2` as an unknown target); its content compiles
  as `q9b_R1v2_main` in `R12.lean`.

**Honest gaps.** (A) (temperate growth of the continuation near the real edge) is open; it is equivalent
to the boundary-value-uniqueness gap. (B) still needs B3c+, B4 and B5, and n ≥ 3 boundary-value
uniqueness. `H1` of R2 is the open core of the Millennium problem.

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
- **Other AI systems** (among them Google Gemini, xAI Grok and Mistral) received self-contained prompt
  packs and gave strategy advice and first drafts. B4a is a repaired version of a Gemini draft. No
  outside draft compiled unchanged; each one was fixed by Claude and compiled here.
- **Correctness comes from the Lean kernel**, not from trusting any AI: a file counts only once it
  compiles with no `sorry` and no new axioms. What a statement *means*, and whether a hypothesis is the
  right one, is human judgement and can still be wrong. Please report issues.

Author and maintainer: Patrick ([@pat198707](https://github.com/pat198707)).

## License

Apache-2.0 (see `LICENSE`). The Yang–Mills statement module is not copied here; CI fetches it from
open-math-agents (Apache-2.0) at the pinned commit.
