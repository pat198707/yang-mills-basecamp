import Mathlib

/-! # C2 (= P4): Laplace glue around B1 with the vacuum atom (camp 3a, pure Mathlib)

A finite measure `ν` on ℝ with no mass on `(-∞, 0)` whose Laplace transform, minus the atom at `0`,
decays like `K·e^{-m r}` gives zero mass to `(0, m)` (`P4.measure_Ioo_eq_zero_of_atom`). The proof
splits the Laplace integral into the atom at `0` and the integral over `(0, ∞)`
(`P4.integral_sub_atom_eq_restrict`) and applies B1 to the restriction to `(0, ∞)`.
`P4.integral_exp_map` is the push-forward form of the Laplace transform.

Proof drafted by ChatGPT (OpenAI) from our outsource pack P4 over three rounds (the last round
supplied the atom decomposition); Claude (Anthropic) fixed seven small mechanical errors (wrong lemma
arguments, `rfl` vs `ring`, simp leftovers) and added the hypothesis `0 ≤ r` that ChatGPT proposed for
the decomposition lemma. Machine-checked on Lean v4.33.1 / Mathlib 0df444a:
https://github.com/pat198707/lean-check/actions/runs/47943749196

The namespace `B1` below repeats `Basecamp/Camp3/B1_LaplaceSupport.lean` so that this file compiles alone. -/

/-!
# B1: Laplace support lemma (camp 3, pure Mathlib)

A finite measure on ℝ carried by `[0, ∞)` whose Laplace transform decays like `K·e^{-m r}`
gives zero mass to `[0, m)` (atom at 0 included); `measure_Ioo_eq_zero` is the `(0, m)` form.
Proof: Chernoff-type bound `e^{-r a} μ([0, a]) ≤ K e^{-m r}` for `a < m`, then `r → ∞` and `a ↑ m`.
-/
open Filter Topology MeasureTheory Set

namespace B1

theorem integrable_exp_neg_mul {μ : Measure ℝ} [IsFiniteMeasure μ] (h0 : μ (Iio 0) = 0)
    {r : ℝ} (hr : 0 ≤ r) : Integrable (fun E => Real.exp (-(r * E))) μ := by
  have hae : ∀ᵐ E ∂μ, 0 ≤ E := by
    rw [ae_iff]
    refine measure_mono_null (fun E hE => ?_) h0
    exact not_le.mp hE
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (by fun_prop : Continuous fun E : ℝ => Real.exp (-(r * E))).aestronglyMeasurable ?_
  filter_upwards [hae] with E hE
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr hE))

theorem measure_Icc_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ] (h0 : μ (Iio 0) = 0) {K m : ℝ}
    (hK : ∀ r : ℝ, 0 ≤ r → ∫ E, Real.exp (-(r * E)) ∂μ ≤ K * Real.exp (-(m * r)))
    {a : ℝ} (ha : a < m) : μ (Icc 0 a) = 0 := by
  set x := μ.real (Icc 0 a) with hx
  have key : ∀ r : ℝ, 0 ≤ r → Real.exp (-(r * a)) * x ≤ K * Real.exp (-(m * r)) := by
    intro r hr
    calc Real.exp (-(r * a)) * x ≤ ∫ E in Icc 0 a, Real.exp (-(r * E)) ∂μ :=
          setIntegral_ge_of_const_le_real measurableSet_Icc (measure_ne_top _ _)
            (fun E hE => Real.exp_le_exp.mpr (by
              have := mul_le_mul_of_nonneg_left hE.2 hr
              linarith))
            (integrable_exp_neg_mul h0 hr).integrableOn
      _ ≤ ∫ E, Real.exp (-(r * E)) ∂μ :=
          setIntegral_le_integral (integrable_exp_neg_mul h0 hr)
            (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      _ ≤ K * Real.exp (-(m * r)) := hK r hr
  have key' : ∀ r : ℝ, 0 ≤ r → x ≤ K * Real.exp (-((m - a) * r)) := by
    intro r hr
    have he : Real.exp (-(m * r)) = Real.exp (-((m - a) * r)) * Real.exp (-(r * a)) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (-(r * a)) * x ≤ Real.exp (-(r * a)) * (K * Real.exp (-((m - a) * r))) :=
      calc Real.exp (-(r * a)) * x ≤ K * Real.exp (-(m * r)) := key r hr
        _ = Real.exp (-(r * a)) * (K * Real.exp (-((m - a) * r))) := by rw [he]; ring
    exact le_of_mul_le_mul_left h2 (Real.exp_pos _)
  have ht : Tendsto (fun r : ℝ => K * Real.exp (-((m - a) * r))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun r : ℝ => (m - a) * r) atTop atTop :=
      tendsto_id.const_mul_atTop (by linarith)
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul K
    simpa [Function.comp_def] using this
  have hx0 : x ≤ 0 := ge_of_tendsto ht (eventually_atTop.2 ⟨0, fun r hr => key' r hr⟩)
  have hxe : x = 0 := le_antisymm hx0 measureReal_nonneg
  exact (measureReal_eq_zero_iff).mp hxe

/-- **B1.** Laplace support lemma (strong form, atom at 0 included). -/
theorem measure_Ico_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ] (h0 : μ (Iio 0) = 0) {K m : ℝ}
    (hK : ∀ r : ℝ, 0 ≤ r → ∫ E, Real.exp (-(r * E)) ∂μ ≤ K * Real.exp (-(m * r))) :
    μ (Ico 0 m) = 0 := by
  have hU : Ico 0 m ⊆ ⋃ n : ℕ, Icc 0 (m - 1 / ((n : ℝ) + 1)) := by
    intro E hE
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) (sub_pos.mpr hE.2)
    exact mem_iUnion.2 ⟨n, hE.1, by linarith⟩
  refine measure_mono_null hU (measure_iUnion_null fun n => ?_)
  refine measure_Icc_eq_zero h0 hK ?_
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  linarith

/-- The form used for the mass gap: no spectral mass in `(0, m)`. -/
theorem measure_Ioo_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ] (h0 : μ (Iio 0) = 0) {K m : ℝ}
    (hK : ∀ r : ℝ, 0 ≤ r → ∫ E, Real.exp (-(r * E)) ∂μ ≤ K * Real.exp (-(m * r))) :
    μ (Ioo 0 m) = 0 :=
  measure_mono_null Ioo_subset_Ico_self (measure_Ico_eq_zero h0 hK)

end B1

open MeasureTheory Set Filter Complex
open scoped ContDiff Topology

namespace P4

/-- Laplace transform of a push-forward (warm-up). -/
theorem integral_exp_map {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {t : X → ℝ} (ht : Measurable t)
    (r : ℝ) :
    ∫ E, Real.exp (-(r * E)) ∂(μ.map t) =
      ∫ x, Real.exp (-(r * t x)) ∂μ := by
  rw [MeasureTheory.integral_map ht.aemeasurable]
  fun_prop

/-- Integral decomposition into the vacuum atom and
the positive-energy restriction. -/
lemma integral_sub_atom_eq_restrict
    {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h0 : ν (Iio 0) = 0) {r : ℝ} (hr : 0 ≤ r) :
    ∫ E, Real.exp (-(r * E)) ∂ν - ν.real {0} =
      ∫ E, Real.exp (-(r * E)) ∂(ν.restrict (Ioi 0)) := by
    let f : ℝ → ℝ := fun E => Real.exp (-(r * E))

    have hf : Integrable f ν := by
      exact B1.integrable_exp_neg_mul h0 hr

    have hneg : ∀ᵐ x ∂ν, x ∉ Iio (0 : ℝ) := by
      rw [ae_iff]
      exact measure_mono_null (fun x hx => by simpa using hx) h0

    have hsplit :
        f =ᵐ[ν]
          (Set.indicator ({0} : Set ℝ) f +
            Set.indicator (Ioi 0) f) := by
      filter_upwards [hneg] with x hx
      simp only [mem_Iio, not_lt] at hx
      by_cases hzero : x = 0
      · subst x
        simp [f]
      · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hzero)
        simp [f, hzero, hpos]

    have hfi : Integrable (Set.indicator ({0} : Set ℝ) f) ν :=
      hf.indicator (measurableSet_singleton 0)

    have hfp : Integrable (Set.indicator (Ioi 0) f) ν :=
      hf.indicator measurableSet_Ioi

    have hsum :
        ∫ x, f x ∂ν =
          ∫ x, Set.indicator ({0} : Set ℝ) f x ∂ν +
          ∫ x, Set.indicator (Ioi 0) f x ∂ν := by
      rw [integral_congr_ae hsplit]
      simp only [Pi.add_apply]
      exact integral_add hfi hfp

    have hatom :
        ∫ x, Set.indicator ({0} : Set ℝ) f x ∂ν =
          ν.real {0} := by
      rw [integral_indicator (measurableSet_singleton 0)]
      simp [f, Real.exp_zero, setIntegral_const]
      rfl

    have hpositive :
        ∫ x, Set.indicator (Ioi 0) f x ∂ν =
          ∫ E, Real.exp (-(r * E)) ∂(ν.restrict (Ioi 0)) := by
      rw [integral_indicator measurableSet_Ioi]

    rw [hsum, hatom, hpositive]
    ring

/-- Vacuum-atom version of the Laplace support lemma:
if the Laplace transform minus the atom
at `0` decays like `K e^{-m r}`, then `ν` gives no
mass to `(0, m)`. -/
theorem measure_Ioo_eq_zero_of_atom {ν : Measure ℝ}
    [IsFiniteMeasure ν] (h0 : ν (Iio 0) = 0) {K m : ℝ}
    (hK : ∀ r : ℝ, 0 ≤ r →
      |∫ E, Real.exp (-(r * E)) ∂ν - ν.real {0}| ≤
        K * Real.exp (-(m * r))) :
    ν (Ioo 0 m) = 0 := by
  let ν' := ν.restrict (Ioi 0)

  have h0' : ν' (Iio 0) = 0 := by
    have hdisj : Iio (0 : ℝ) ∩ Ioi 0 = ∅ := by
      ext x
      simp
      intro h; exact h.le
    simp [ν', Measure.restrict_apply, hdisj]

  have hbound : ∀ r : ℝ, 0 ≤ r →
      ∫ E, Real.exp (-(r * E)) ∂ν' ≤
        K * Real.exp (-(m * r)) := by
    intro r hr
    have hsplit := integral_sub_atom_eq_restrict h0 hr
    calc
      ∫ E, Real.exp (-(r * E)) ∂ν' =
          ∫ E, Real.exp (-(r * E)) ∂ν - ν.real {0} :=
        hsplit.symm
      _ ≤ |∫ E, Real.exp (-(r * E)) ∂ν - ν.real {0}| :=
        le_abs_self _
      _ ≤ K * Real.exp (-(m * r)) := hK r hr

  have hmeasure : ν' (Ioo 0 m) = 0 :=
    B1.measure_Ioo_eq_zero h0' hbound

  have hsubset : Ioo (0 : ℝ) m ⊆ Ioi 0 := by
    intro x hx
    exact hx.1

  calc
    ν (Ioo 0 m) = ν (Ioo 0 m ∩ Ioi 0) := by
      congr 1
      exact (Set.inter_eq_left.mpr hsubset).symm
    _ = ν' (Ioo 0 m) := by
      simp [ν', Measure.restrict_apply, Set.inter_comm]
    _ = 0 := hmeasure

end P4
