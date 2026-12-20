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

namespace C5b

theorem tendsto_laplace_atTop {ν : Measure ℝ} [IsFiniteMeasure ν] (h0 : ν (Iio 0) = 0) :
    Tendsto (fun r : ℝ => ∫ E, Real.exp (-(r * E)) ∂ν) atTop (𝓝 (ν.real {0})) := by
  have hpos : ∀ᵐ E ∂ν, 0 ≤ E := by
    rw [ae_iff]
    convert h0 using 2
    ext E
    simp [not_le]
  rw [← integral_indicator_one (measurableSet_singleton (0 : ℝ))]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun r =>
      (by fun_prop : Continuous fun E : ℝ => Real.exp (-(r * E))).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    filter_upwards [hpos] with E hE
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr hE))
  · exact integrable_const _
  · filter_upwards [hpos] with E hE
    rcases hE.lt_or_eq with hE | hE
    · have hne : E ≠ 0 := hE.ne'
      have hind : ({0} : Set ℝ).indicator (1 : ℝ → ℝ) E = 0 := by
        simp [hne]
      rw [hind]
      have h1 : Tendsto (fun r : ℝ => -(r * E)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hE)
      exact Real.tendsto_exp_atBot.comp h1
    · subst hE
      have hind : ({0} : Set ℝ).indicator (1 : ℝ → ℝ) 0 = 1 := by simp
      rw [hind]
      simp

theorem const_eq_atom {ν : Measure ℝ} [IsFiniteMeasure ν] (h0 : ν (Iio 0) = 0) {K m c : ℝ}
    (hm : 0 < m)
    (hK : ∀ r : ℝ, 0 ≤ r → |∫ E, Real.exp (-(r * E)) ∂ν - c| ≤ K * Real.exp (-(m * r))) :
    c = ν.real {0} := by
  have hg : Tendsto (fun r : ℝ => K * Real.exp (-(m * r))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => -(m * r)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hm)
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul K
    simpa [Function.comp] using h2
  have hlim : Tendsto (fun r : ℝ => ∫ E, Real.exp (-(r * E)) ∂ν) atTop (𝓝 c) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _) ?_ hg
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    rw [Real.norm_eq_abs]
    exact hK r hr
  exact tendsto_nhds_unique hlim (tendsto_laplace_atTop h0)

/-- Ready for C2: the bound with an arbitrary subtracted constant gives the bound with the atom. -/
theorem bound_with_atom {ν : Measure ℝ} [IsFiniteMeasure ν] (h0 : ν (Iio 0) = 0) {K m c : ℝ}
    (hm : 0 < m)
    (hK : ∀ r : ℝ, 0 ≤ r → |∫ E, Real.exp (-(r * E)) ∂ν - c| ≤ K * Real.exp (-(m * r))) :
    ∀ r : ℝ, 0 ≤ r → |∫ E, Real.exp (-(r * E)) ∂ν - ν.real {0}| ≤ K * Real.exp (-(m * r)) := by
  rw [← const_eq_atom h0 hm hK]
  exact hK

end C5b

/-! # C5c: P4 step with the complex bound H2 provides (camp 3a, pure Mathlib)
= C2 (P4.measure_Ioo_eq_zero_of_atom, verbatim) + C5b (verbatim) + the glue below. Scratch file, no submission. -/

namespace C5c

open MeasureTheory Set Filter

theorem measure_Ioo_eq_zero_of_complex_bound {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h0 : ν (Iio 0) = 0) {K m : ℝ} {c : ℂ} (hm : 0 < m)
    (hK : ∀ r : ℝ, 0 ≤ r →
      ‖((∫ E, Real.exp (-(r * E)) ∂ν : ℝ) : ℂ) - c‖ ≤ K * Real.exp (-(m * r))) :
    ν (Ioo 0 m) = 0 := by
  have hre : ∀ r : ℝ, 0 ≤ r →
      |∫ E, Real.exp (-(r * E)) ∂ν - c.re| ≤ K * Real.exp (-(m * r)) := by
    intro r hr
    refine le_trans ?_ (hK r hr)
    have h := Complex.abs_re_le_norm (((∫ E, Real.exp (-(r * E)) ∂ν : ℝ) : ℂ) - c)
    simpa using h
  exact P4.measure_Ioo_eq_zero_of_atom h0 (C5b.bound_with_atom h0 hm hre)

/-- Push-forward form (ν = μ.map t, e.g. μ = energyMomentum.diagonal ψ, t = time). -/
theorem map_Ioo_eq_zero_of_complex_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {t : X → ℝ} (ht : Measurable t) (h0 : μ.map t (Iio 0) = 0)
    {K m : ℝ} {c : ℂ} (hm : 0 < m)
    (hK : ∀ r : ℝ, 0 ≤ r →
      ‖((∫ x, Real.exp (-(r * t x)) ∂μ : ℝ) : ℂ) - c‖ ≤ K * Real.exp (-(m * r))) :
    μ.map t (Ioo 0 m) = 0 := by
  refine measure_Ioo_eq_zero_of_complex_bound (K := K) (c := c) h0 hm ?_
  intro r hr
  rw [P4.integral_exp_map μ ht r]
  exact hK r hr

end C5c


namespace C5a

theorem diagonal_eq_zero_iff {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace α] (μ : H → Measure α) [∀ ψ, IsFiniteMeasure (μ ψ)]
    (P : H →L[ℂ] H) {s : Set α} (hdiag : ∀ ψ, (μ ψ).real s = ‖P ψ‖ ^ 2) (ψ : H) :
    μ ψ s = 0 ↔ P ψ = 0 := by
  constructor
  · intro h
    have hr : (μ ψ).real s = 0 := by
      rw [measureReal_eq_zero_iff]
      exact h
    have hn : ‖P ψ‖ ^ 2 = 0 := (hdiag ψ).symm.trans hr
    have hn0 : ‖P ψ‖ = 0 := by nlinarith [norm_nonneg (P ψ)]
    exact norm_eq_zero.mp hn0
  · intro h
    have hr : (μ ψ).real s = 0 := by
      rw [hdiag ψ, h]
      simp
    rw [measureReal_eq_zero_iff] at hr
    exact hr

/-- Closed-span form of P7: vanishing on `D` propagates to the closed linear span of `D`. -/
theorem diagonal_eq_zero_on_closedSpan {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace α] (μ : H → Measure α) [∀ ψ, IsFiniteMeasure (μ ψ)]
    (P : H →L[ℂ] H) {s : Set α} (hdiag : ∀ ψ, (μ ψ).real s = ‖P ψ‖ ^ 2)
    (D : Set H) (hμD : ∀ ψ ∈ D, μ ψ s = 0) :
    ∀ ψ ∈ (Submodule.span ℂ D).topologicalClosure, μ ψ s = 0 := by
  have hspan : Submodule.span ℂ D ≤ LinearMap.ker (P : H →ₗ[ℂ] H) := by
    rw [Submodule.span_le]
    intro ψ hψ
    exact (diagonal_eq_zero_iff μ P hdiag ψ).1 (hμD ψ hψ)
  have hclosed : IsClosed ((LinearMap.ker (P : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) :=
    P.isClosed_ker
  intro ψ hψ
  have hker : ψ ∈ LinearMap.ker (P : H →ₗ[ℂ] H) :=
    Submodule.topologicalClosure_minimal (Submodule.span ℂ D) hspan hclosed hψ
  exact (diagonal_eq_zero_iff μ P hdiag ψ).2 hker

/-- With the vacuum: D ∪ {Ω} (vacuum atom handled separately by C5's caller). -/
theorem diagonal_eq_zero_on_closedSpan_insert {H α : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [MeasurableSpace α] (μ : H → Measure α) [∀ ψ, IsFiniteMeasure (μ ψ)]
    (P : H →L[ℂ] H) {s : Set α} (hdiag : ∀ ψ, (μ ψ).real s = ‖P ψ‖ ^ 2)
    (Ω : H) (D : Set H) (hμD : ∀ ψ ∈ D, μ ψ s = 0) (hμΩ : μ Ω s = 0) :
    ∀ ψ ∈ (Submodule.span ℂ (insert Ω D)).topologicalClosure, μ ψ s = 0 := by
  apply diagonal_eq_zero_on_closedSpan μ P hdiag
  intro ψ hψ
  rcases hψ with rfl | hψ
  · exact hμΩ
  · exact hμD ψ hψ

end C5a

/-! # C5d: closed-span spectral gap from per-vector complex clustering bounds (camp 3a, pure Mathlib)
= C5c accepted (minus #print) + C5a namespace verbatim + the glue below. Scratch file, no submission. -/

namespace C5d

open MeasureTheory Set Filter

theorem closedSpan_gap {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace X] (μ : H → Measure X) [∀ ψ, IsFiniteMeasure (μ ψ)] {t : X → ℝ}
    (ht : Measurable t) {m : ℝ} (hm : 0 < m) (P : H →L[ℂ] H)
    (hdiag : ∀ ψ, ((μ ψ).map t).real (Ioo 0 m) = ‖P ψ‖ ^ 2)
    (h0 : ∀ ψ, (μ ψ).map t (Iio 0) = 0) (D : Set H)
    (hD : ∀ ψ ∈ D, ∃ K : ℝ, ∃ c : ℂ, ∀ r : ℝ, 0 ≤ r →
      ‖((∫ x, Real.exp (-(r * t x)) ∂(μ ψ) : ℝ) : ℂ) - c‖ ≤ K * Real.exp (-(m * r))) :
    ∀ ψ ∈ (Submodule.span ℂ D).topologicalClosure, (μ ψ).map t (Ioo 0 m) = 0 := by
  haveI hfin : ∀ ψ, IsFiniteMeasure ((fun ψ => (μ ψ).map t) ψ) :=
    fun ψ => Measure.isFiniteMeasure_map (μ ψ) t
  refine C5a.diagonal_eq_zero_on_closedSpan (fun ψ => (μ ψ).map t) P hdiag D ?_
  intro ψ hψ
  obtain ⟨K, c, hK⟩ := hD ψ hψ
  exact C5c.map_Ioo_eq_zero_of_complex_bound (μ ψ) ht (h0 ψ) (K := K) (c := c) hm hK

end C5d

#print axioms C5d.closedSpan_gap
