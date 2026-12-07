import Mathlib

/-! # C1 (= P7): from a dense set of states to all states (camp 3a, pure Mathlib)

A bounded operator that kills the vacuum and a set whose closure contains the orthogonal complement
of the vacuum is zero; measure form: if diagonal measures `μ ψ` with `(μ ψ).real s = ‖P ψ‖ ^ 2`
vanish on `s` for ψ in that set and at the vacuum, they vanish for every ψ.

Proof drafted by ChatGPT (OpenAI) from our outsource pack P7 and machine-checked unchanged on
Lean v4.33.1 / Mathlib 0df444a: https://github.com/pat198707/lean-check/actions/runs/47908692319 -/

open MeasureTheory Set Filter Complex
open scoped ContDiff Topology

namespace P7

/-- A bounded operator that kills the vacuum and a set
whose closure contains the
orthogonal complement of the vacuum is zero. -/
theorem eq_zero_of_dense {H : Type*}
[NormedAddCommGroup H] [InnerProductSpace ℂ H]
[CompleteSpace H]
    (Q : H →L[ℂ] H) (Ω : H) (D : Set H) (hD : ((ℂ ∙
Ω)ᗮ : Set H) ⊆ closure D)
    (hQD : ∀ ψ ∈ D, Q ψ = 0) (hQΩ : Q Ω = 0) : Q = 0
:= by
  have hzero : EqOn Q (fun _ : H => (0 : H)) D := by
    intro ψ hψ
    exact hQD ψ hψ

  have hclosure : EqOn Q (fun _ : H => (0 : H)) (closure D) :=
    hzero.closure Q.continuous continuous_const

  have hQorth : ∀ z ∈ (ℂ ∙ Ω)ᗮ, Q z = 0 := by
    intro z hz
    exact hclosure (hD hz)

  apply ContinuousLinearMap.ext
  intro v

  obtain ⟨y, hy, z, hz, hv⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := ℂ ∙ Ω) v

  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hy

  have hQy : Q y = 0 := by
    rw [← ha, map_smul, hQΩ, smul_zero]

  have hQz : Q z = 0 := hQorth z hz

  calc
    Q v = Q (y + z) := by rw [hv]
    _ = Q y + Q z := map_add Q y z
    _ = 0 := by rw [hQy, hQz, add_zero]

/-- Measure form: diagonal measures `μ ψ` with `(μ
ψ).real s = ‖P ψ‖ ^ 2` for one measurable `s`;
if `μ ψ s = 0` on `D` and at the vacuum, then `μ ψ s =
0` for every `ψ`. -/
theorem diagonal_eq_zero {H α : Type*}
[NormedAddCommGroup H] [InnerProductSpace ℂ H]
[CompleteSpace H]
    [MeasurableSpace α] (μ : H → Measure α) [∀ ψ,
IsFiniteMeasure (μ ψ)]
    (P : H →L[ℂ] H) {s : Set α} (hdiag : ∀ ψ, (μ
ψ).real s = ‖P ψ‖ ^ 2)
    (Ω : H) (D : Set H) (hD : ((ℂ ∙ Ω)ᗮ : Set H) ⊆
closure D)
    (hμD : ∀ ψ ∈ D, μ ψ s = 0) (hμΩ : μ Ω s = 0) : ∀
ψ, μ ψ s = 0 := by

  have hPD : ∀ ψ ∈ D, P ψ = 0 := by
    intro ψ hψ

    have hreal : (μ ψ).real s = 0 := by
      rw [measureReal_eq_zero_iff]
      exact hμD ψ hψ

    have hnorm : ‖P ψ‖ ^ 2 = 0 :=
      (hdiag ψ).symm.trans hreal

    have hnormzero : ‖P ψ‖ = 0 := by
      nlinarith [norm_nonneg (P ψ)]

    exact norm_eq_zero.mp hnormzero

  have hPΩ : P Ω = 0 := by
    have hreal : (μ Ω).real s = 0 := by
      rw [measureReal_eq_zero_iff]
      exact hμΩ

    have hnorm : ‖P Ω‖ ^ 2 = 0 :=
      (hdiag Ω).symm.trans hreal

    have hnormzero : ‖P Ω‖ = 0 := by
      nlinarith [norm_nonneg (P Ω)]

    exact norm_eq_zero.mp hnormzero

  have hPzero : P = 0 :=
    eq_zero_of_dense P Ω D hD hPD hPΩ

  intro ψ

  have hreal : (μ ψ).real s = 0 := by
    rw [hdiag ψ, hPzero]
    simp

  rw [measureReal_eq_zero_iff] at hreal
  exact hreal

end P7
