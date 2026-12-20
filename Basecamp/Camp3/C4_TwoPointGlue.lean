import Mathlib
/-! # C4x: local (per p-window, non-measurable) ℝ≥0∞ weights ⇒ C4w's `hA` (pure Mathlib)

C4t.pointwise_domination gives, for each p-window Sset = [-T,T], a weight K_T that is only
AEMeasurable and depends on T. C4w.cut_family wants ONE Measurable weight per box index n, finite on every [-T,T].
Fix: the minimal weight M_n p := ⨆_{w ∈ D} ofReal (‖f p w‖ · Im w ^ α₀), D a countable dense subset of the box.
M_n is measurable (countable sup), bounds f on the whole box (continuity of f p in w), and M_n ≤ K_T on [-T,T],
so ∫⁻_{[-T,T]} M_n ≤ ∫⁻_{[-T,T]} K_T < ∞. No measurability of K_T is needed. -/

open MeasureTheory Set Complex Filter
open scoped ENNReal Topology

namespace C4x

theorem enorm_split (z : ℂ) {t α : ℝ} (ht : 0 < t) :
    ‖z‖ₑ = ENNReal.ofReal (t ^ (-α)) * ENNReal.ofReal (‖z‖ * t ^ α) := by
  have hne : t ^ α ≠ 0 := (Real.rpow_pos_of_pos ht α).ne'
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← ofReal_norm z]
  congr 1
  rw [Real.rpow_neg ht.le, mul_comm ‖z‖, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

theorem key_le {z : ℂ} {t α : ℝ} (ht : 0 < t) {k : ℝ≥0∞}
    (h : ‖z‖ₑ ≤ ENNReal.ofReal (t ^ (-α)) * k) : ENNReal.ofReal (‖z‖ * t ^ α) ≤ k := by
  have hsplit : ENNReal.ofReal (‖z‖ * t ^ α) = ‖z‖ₑ * ENNReal.ofReal (t ^ α) := by
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  have hone : ENNReal.ofReal (t ^ (-α)) * ENNReal.ofReal (t ^ α) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht, neg_add_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  rw [hsplit]
  calc ‖z‖ₑ * ENNReal.ofReal (t ^ α) ≤ ENNReal.ofReal (t ^ (-α)) * k * ENNReal.ofReal (t ^ α) := by
        gcongr
    _ = k * (ENNReal.ofReal (t ^ (-α)) * ENNReal.ofReal (t ^ α)) := by ring
    _ = k := by rw [hone, mul_one]

theorem hA_of_local {c₀ α₀ : ℝ} {f : ℝ → ℂ → ℂ}
    (hfm : StronglyMeasurable (Function.uncurry f))
    (hf : ∀ p, ∀ R : ℝ, DifferentiableOn ℂ (f p) (Ioo (-R) R ×ℂ Ioo 0 c₀))
    (hloc : ∀ n T : ℕ, ∃ K : ℝ → ℝ≥0∞, (∫⁻ p in Icc (-(T : ℝ)) T, K p ≠ ∞) ∧
      ∀ p ∈ Icc (-(T : ℝ)) T, ∀ w ∈ Ioo (-(n : ℝ)) n ×ℂ Ioo 0 c₀,
        ‖f p w‖ₑ ≤ ENNReal.ofReal (w.im ^ (-α₀)) * K p) :
    ∀ n : ℕ, ∃ K : ℝ → ℝ≥0∞, Measurable K ∧
      (∀ T : ℕ, ∫⁻ p in Icc (-(T : ℝ)) T, K p ≠ ∞) ∧
      ∀ p, ∀ w ∈ Ioo (-(n : ℝ)) n ×ℂ Ioo 0 c₀, ‖f p w‖ₑ ≤ ENNReal.ofReal (w.im ^ (-α₀)) * K p := by
  intro n
  classical
  set U : Set ℂ := Ioo (-(n : ℝ)) n ×ℂ Ioo 0 c₀ with hU
  have hUo : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense ℂ
  set D : Set ℂ := s ∩ U with hD
  have hDc : D.Countable := hsc.mono inter_subset_left
  set ψ : ℝ → ℂ → ℝ≥0∞ := fun p w => ENNReal.ofReal (‖f p w‖ * w.im ^ α₀) with hψ
  set M : ℝ → ℝ≥0∞ := fun p => ⨆ w ∈ D, ψ p w with hM
  have hψm : ∀ w, Measurable fun p => ψ p w := by
    intro w
    have h1 : Measurable fun p => f p w :=
      hfm.measurable.comp (measurable_id.prodMk measurable_const)
    exact ENNReal.measurable_ofReal.comp (h1.norm.mul_const _)
  have hMm : Measurable M := Measurable.biSup D hDc fun w _ => hψm w
  have hle : ∀ p, ∀ w ∈ U, ψ p w ≤ M p := by
    intro p w hw
    have hcont : ContinuousOn (ψ p) U := by
      have hfc : ContinuousOn (f p) U := (hf p n).continuousOn
      have him : ContinuousOn (fun w : ℂ => w.im ^ α₀) U := by
        intro x hx
        exact (Complex.continuous_im.continuousAt.rpow_const (Or.inl hx.2.1.ne')).continuousWithinAt
      exact ENNReal.continuous_ofReal.comp_continuousOn (hfc.norm.mul him)
    have hcl : w ∈ closure D := by
      have h2 := hsd.open_subset_closure_inter hUo hw
      rwa [inter_comm] at h2
    haveI : (𝓝[D] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have ht : Tendsto (ψ p) (𝓝[D] w) (𝓝 (ψ p w)) :=
      ((hcont w hw).mono inter_subset_right).tendsto
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact le_iSup₂ (f := fun w (_ : w ∈ D) => ψ p w) y hy
  refine ⟨M, hMm, ?_, ?_⟩
  · intro T
    obtain ⟨K, hKi, hKb⟩ := hloc n T
    refine ne_top_of_le_ne_top hKi (lintegral_mono_ae ?_)
    refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun p hp => ?_)
    exact iSup₂_le fun w hw => key_le hw.2.2.1 (hKb p hp w hw.2)
  · intro p w hw
    rw [enorm_split (f p w) (α := α₀) hw.2.1]
    gcongr
    exact hle p w hw

end C4x

#print axioms C4x.hA_of_local
