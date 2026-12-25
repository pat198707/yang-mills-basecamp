import Mathlib

/-!
# C4tp: product tests `p ↦ t(p.1) * g(p.2)` on `ℝ × E` are smooth with compact support (camp 3, pure Mathlib)

Step 4 of the C4pv plan: discharges the hypotheses `h0 hc0 h1 hc1` of `c4pv_product_boundary_diff` /
`c4px_smeared_diff_tendsto` (ContDiff + HasCompactSupport of `fun p : ℝ × Space => t p.1 * g p.2`)
from a real time test in the `factorClass` form (smooth, zero off some `Icc (-R) R`) and a spatial
`C_c^∞` test `g`. `E` is any finite-dimensional real normed space (`Space` in the statement).
-/

namespace C4tp

open Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_prod_test {t : ℝ → ℂ} {g : E → ℂ} (ht : ContDiff ℝ ∞ t) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p : ℝ × E => t p.1 * g p.2) :=
  (ht.comp contDiff_fst).mul (hg.comp contDiff_snd)

theorem hasCompactSupport_prod_test {t : ℝ → ℂ} {g : E → ℂ} (ht : HasCompactSupport t)
    (hg : HasCompactSupport g) : HasCompactSupport (fun p : ℝ × E => t p.1 * g p.2) := by
  refine HasCompactSupport.intro (ht.isCompact.prod hg.isCompact) fun p hp => ?_
  rw [mem_prod, not_and_or] at hp
  rcases hp with h | h
  · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]

/-- A real `factorClass`-type test, viewed as a complex function, is smooth. -/
theorem contDiff_ofReal_test {t : ℝ → ℝ} (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ (fun x => (t x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp ht

/-- A real test vanishing off `Icc (-R) R`, viewed as a complex function, has compact support. -/
theorem hasCompactSupport_ofReal_test {t : ℝ → ℝ} {R : ℝ} (hR : ∀ x, x ∉ Icc (-R) R → t x = 0) :
    HasCompactSupport (fun x => (t x : ℂ)) :=
  HasCompactSupport.intro isCompact_Icc fun x hx => by rw [hR x hx, Complex.ofReal_zero]

set_option maxHeartbeats 1000000 in
/-- Packaged: `factorClass`-form time test ⊗ spatial `C_c^∞` test. -/
theorem prod_test_of_factorClass {t : ℝ → ℝ}
    (ht : ContDiff ℝ ∞ t ∧ ∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t x = 0)
    {g : E → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ContDiff ℝ ∞ (fun p : ℝ × E => (t p.1 : ℂ) * g p.2) ∧
      HasCompactSupport (fun p : ℝ × E => (t p.1 : ℂ) * g p.2) := by
  obtain ⟨hs, R, hR⟩ := ht
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => (t x : ℂ)) := contDiff_ofReal_test hs
  have h2 : HasCompactSupport (fun x : ℝ => (t x : ℂ)) := hasCompactSupport_ofReal_test hR
  exact And.intro (contDiff_prod_test (E := E) (t := fun x : ℝ => (t x : ℂ)) h1 hg)
    (hasCompactSupport_prod_test (E := E) (t := fun x : ℝ => (t x : ℂ)) h2 hgc)

end C4tp

#print axioms C4tp.contDiff_prod_test
#print axioms C4tp.hasCompactSupport_prod_test
#print axioms C4tp.contDiff_ofReal_test
#print axioms C4tp.hasCompactSupport_ofReal_test
#print axioms C4tp.prod_test_of_factorClass
