import Mathlib
/-! # C4e32: local integrability of a function dominated on boxes by an integrable parameter weight (camp 3, pure Mathlib)

If `E : ℝ × ℝ → ℂ` is a.e. strongly measurable and on every box `[-R, R] × [A, B]` satisfies
`‖E (p, u)‖ ≤ M · K p` with `K` integrable on `[-R, R]`, then `E` is locally integrable on `ℝ × ℝ`. This is the
shape the edge bound of the primitive chain gives (linear in the parameter weight), so it discharges the
local-integrability input of the strip argument. The C4loc theorems are repeated unchanged below. -/

open MeasureTheory Set

namespace C4loc

theorem locallyIntegrable_of_boxes {E : ℝ × ℝ → ℂ}
    (hE : ∀ R A B : ℝ, IntegrableOn E (Prod.fst ⁻¹' Icc (-R) R ∩ Prod.snd ⁻¹' Icc A B)) :
    LocallyIntegrable E := by
  rw [locallyIntegrable_iff]
  intro k hk
  obtain ⟨r, hr⟩ := hk.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine (hE r (-r) r).mono_set ?_
  intro p hp
  have hp' : ‖p‖ ≤ r := by simpa [dist_zero_right] using hr hp
  have h1 : |p.1| ≤ r := le_trans (by simpa using norm_fst_le p) hp'
  have h2 : |p.2| ≤ r := le_trans (by simpa using norm_snd_le p) hp'
  exact ⟨abs_le.1 h1, abs_le.1 h2⟩

/-- The converse direction (any locally integrable `E` satisfies the box hypothesis of `C4e16` for every `R`). -/
theorem boxes_of_locallyIntegrable {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E) (R A B : ℝ) :
    IntegrableOn E (Prod.fst ⁻¹' Icc (-R) R ∩ Prod.snd ⁻¹' Icc A B) := by
  have hc : IsCompact (Icc (-R) R ×ˢ Icc A B) := isCompact_Icc.prod isCompact_Icc
  exact hE.integrableOn_isCompact hc

end C4loc

section C4e32part
open MeasureTheory Set

namespace C4e32

/-- **Box domination gives local integrability.** -/
theorem locallyIntegrable_of_dom {E : ℝ × ℝ → ℂ} (hm : AEStronglyMeasurable E)
    (hb : ∀ R A B : ℝ, ∃ M : ℝ, ∃ K : ℝ → ℝ, IntegrableOn K (Icc (-R) R) ∧
      ∀ q ∈ Icc (-R) R ×ˢ Icc A B, ‖E q‖ ≤ M * K q.1) :
    LocallyIntegrable E := by
  refine C4loc.locallyIntegrable_of_boxes fun R A B => ?_
  obtain ⟨M, K, hK, hle⟩ := hb R A B
  show IntegrableOn E (Icc (-R) R ×ˢ Icc A B)
  have hone : IntegrableOn (fun _ : ℝ => (M : ℝ)) (Icc A B) := continuous_const.integrableOn_Icc
  have hg : Integrable (fun q : ℝ × ℝ => K q.1 * M)
      (Measure.prod ((volume : Measure ℝ).restrict (Icc (-R) R)) ((volume : Measure ℝ).restrict (Icc A B))) :=
    Integrable.mul_prod hK hone
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hg
  refine hg.mono' hm.restrict ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q hq
  rw [mul_comm]
  exact hle q hq

end C4e32
end C4e32part

#print axioms C4e32.locallyIntegrable_of_dom
