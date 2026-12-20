import Mathlib

/-!
# C4cg: circle geometry for `hcirc` of `C4cl.hloc_of_circle` (pure Mathlib)

For `u = circleMap w₀ (3/4 · Im w₀) θ` (Im w₀ > 0) and real `a`, the pair `z = ![a - u, a + u]`
satisfies the side conditions of (A)(b): `‖z i‖ ≤ |a| + ‖w₀‖ + (3/4) Im w₀` for both `i`, and the
time-ordered gap `Im z 1 - Im z 0 = 2 Im u ≥ Im w₀ / 2 ≥ min (Im w₀/2) 1`, uniformly in `θ`.
-/

open Complex Metric Real

namespace C4cg

theorem norm_circle_sub {w₀ : ℂ} {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    ‖circleMap w₀ R θ - w₀‖ = R := by
  rw [circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hR]

theorem im_circle_ge {w₀ : ℂ} (hw₀ : 0 < w₀.im) (θ : ℝ) :
    w₀.im / 4 ≤ (circleMap w₀ (3 / 4 * w₀.im) θ).im := by
  have hR : 0 ≤ 3 / 4 * w₀.im := by linarith
  have h1 : |(circleMap w₀ (3 / 4 * w₀.im) θ - w₀).im|
      ≤ ‖circleMap w₀ (3 / 4 * w₀.im) θ - w₀‖ := Complex.abs_im_le_norm _
  rw [norm_circle_sub hR, Complex.sub_im] at h1
  have h2 := (abs_le.1 h1).1
  linarith

theorem norm_circle_le {w₀ : ℂ} {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    ‖circleMap w₀ R θ‖ ≤ ‖w₀‖ + R := by
  have h := norm_add_le w₀ (circleMap w₀ R θ - w₀)
  have e : w₀ + (circleMap w₀ R θ - w₀) = circleMap w₀ R θ := by ring
  rw [e, norm_circle_sub hR] at h
  exact h

/-- Generic packaging: any `u` with `‖u‖ ≤ B` and `δ ≤ 2 Im u` gives (A)(b)'s side conditions
for `z = ![a - u, a + u]` with radius `|a| + B` and gap `δ`. -/
theorem fin2_bounds (a : ℝ) (u : ℂ) {B δ : ℝ} (hn : ‖u‖ ≤ B) (hδ : δ ≤ 2 * u.im) :
    (∀ i : Fin 2, ‖(![(a : ℂ) - u, (a : ℂ) + u] : Fin 2 → ℂ) i‖ ≤ |a| + B) ∧
    (∀ i j : Fin 2, i < j →
      δ ≤ ((![(a : ℂ) - u, (a : ℂ) + u] : Fin 2 → ℂ) j).im
        - ((![(a : ℂ) - u, (a : ℂ) + u] : Fin 2 → ℂ) i).im) := by
  have ha : ‖(a : ℂ)‖ = |a| := by rw [Complex.norm_real, Real.norm_eq_abs]
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · show ‖(a : ℂ) - u‖ ≤ |a| + B
      calc ‖(a : ℂ) - u‖ ≤ ‖(a : ℂ)‖ + ‖u‖ := norm_sub_le _ _
        _ ≤ |a| + B := by rw [ha]; linarith
    · show ‖(a : ℂ) + u‖ ≤ |a| + B
      calc ‖(a : ℂ) + u‖ ≤ ‖(a : ℂ)‖ + ‖u‖ := norm_add_le _ _
        _ ≤ |a| + B := by rw [ha]; linarith
  · have hv : (i : ℕ) < (j : ℕ) := Fin.lt_iff_val_lt_val.1 hij
    have hj2 : (j : ℕ) < 2 := j.isLt
    have hi0 : i = 0 := Fin.ext (by show (i : ℕ) = 0; omega)
    have hj1 : j = 1 := Fin.ext (by show (j : ℕ) = 1; omega)
    subst hi0 hj1
    show δ ≤ ((a : ℂ) + u).im - ((a : ℂ) - u).im
    rw [Complex.add_im, Complex.sub_im, Complex.ofReal_im]
    linarith

/-- The circle `|u - w₀| = (3/4) Im w₀` instance, uniform in `θ`. -/
theorem circle_side_conditions (a : ℝ) {w₀ : ℂ} (hw₀ : 0 < w₀.im) (θ : ℝ) :
    (∀ i : Fin 2, ‖(![(a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) θ,
        (a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) θ] : Fin 2 → ℂ) i‖
        ≤ |a| + (‖w₀‖ + 3 / 4 * w₀.im)) ∧
    (∀ i j : Fin 2, i < j →
      min (w₀.im / 2) 1 ≤ ((![(a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) θ,
          (a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) θ] : Fin 2 → ℂ) j).im
        - ((![(a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) θ,
          (a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) θ] : Fin 2 → ℂ) i).im) := by
  have hR : 0 ≤ 3 / 4 * w₀.im := by linarith
  have him := im_circle_ge hw₀ θ
  have hm := min_le_left (w₀.im / 2) 1
  exact fin2_bounds a _ (norm_circle_le hR θ) (by linarith)

theorem gap_pos {w₀ : ℂ} (hw₀ : 0 < w₀.im) : 0 < min (w₀.im / 2) 1 :=
  lt_min (by linarith) one_pos

end C4cg

#print axioms C4cg.norm_circle_sub
#print axioms C4cg.im_circle_ge
#print axioms C4cg.norm_circle_le
#print axioms C4cg.fin2_bounds
#print axioms C4cg.circle_side_conditions
#print axioms C4cg.gap_pos
