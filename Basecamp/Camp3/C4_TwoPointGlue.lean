import Mathlib
/-! # C4zs: spacetime splits measure-preservingly into time × space (camp 3, pure Mathlib)

On `EuclideanSpace ℝ (Fin (n + 1))` with the LAST coordinate as time and the first `n` coordinates
(`Fin.castSucc`) as space, the map `x ↦ (x (last n), (x ∘ castSucc as a Euclidean vector))` is measure preserving
onto `ℝ × EuclideanSpace ℝ (Fin n)` with the product measure. So a spacetime integral is an integral over time
and space. For `n = 3` the two components are definitionally the `time` and `spatial` maps of a spacetime whose
time axis is the last one. -/

open MeasureTheory

namespace C4zs

/-- The time × space split as a measurable equivalence. -/
noncomputable def splitE (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin n) :=
  (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin n → ℝ))))

lemma splitE_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    splitE n x = (x (Fin.last n), WithLp.toLp 2 (fun i : Fin n => x (Fin.castSucc i))) := by
  refine Prod.ext rfl ?_
  show WithLp.toLp 2 (fun i : Fin n => WithLp.ofLp x (Fin.succAbove (Fin.last n) i))
    = WithLp.toLp 2 (fun i : Fin n => x (Fin.castSucc i))
  simp only [Fin.succAbove_last_apply]
  try rfl

/-- **Time × space split is measure preserving.** -/
theorem measurePreserving_splitE (n : ℕ) :
    MeasurePreserving (splitE n) (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin n))) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  exact h3.comp (h2.comp h1)

/-- **Spacetime integral = integral over time × space.** -/
theorem integral_timeSpace {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : ℝ × EuclideanSpace ℝ (Fin n) → G) :
    ∫ x : EuclideanSpace ℝ (Fin (n + 1)),
        F (x (Fin.last n), WithLp.toLp 2 (fun i : Fin n => x (Fin.castSucc i)))
      = ∫ p : ℝ × EuclideanSpace ℝ (Fin n), F p := by
  rw [← (measurePreserving_splitE n).integral_comp' F]
  simp only [splitE_apply]

end C4zs

#print axioms C4zs.measurePreserving_splitE
#print axioms C4zs.integral_timeSpace
