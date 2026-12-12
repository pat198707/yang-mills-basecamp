import Mathlib

/-! # C3: from smooth tensor tests to arbitrary tests (camp 3, pure Mathlib)

If `H : E × F → V` is locally integrable for a product of s-finite measures on finite-dimensional
real spaces and `∫ (f p.1 * g p.2) • H p = 0` for all smooth compactly supported `f`, `g`, then
the integral of `H` against ANY real weight vanishes, both as a product integral and as an
iterated integral `∫ x, ∫ y, (f x * g y) • H (x, y)`. In particular this covers continuous
compactly supported tests `f`, `g`, the class used in the clustering hypothesis, while the
boundary-value step only produces smooth tensor tests.

The first part is the tensor-test lemma `B3c.ae_eq_zero_of_integral_tensor_smul_eq_zero`
(smooth cutoffs, Stone-Weierstrass, then `ae_eq_zero_of_integral_contDiff_smul_eq_zero`),
copied unchanged. The new part (namespace `C3`) uses that `H = 0` almost everywhere on the
product, hence for almost every `x` the slice `H (x, ·)` is zero almost everywhere. No
integrability of the weights is needed: every integrand is zero almost everywhere.
-/
open MeasureTheory Set
open scoped ContDiff Manifold

namespace B3c

variable {E F V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {μ : Measure E} {ν : Measure F} [SFinite μ] [SFinite ν]

private lemma hasCompactSupport_of_support_subset_thickening {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {K : Set G} (hK : IsCompact K) {φ : G → ℝ} (hφ : Function.support φ ⊆ Metric.thickening 1 K) :
    HasCompactSupport φ := by
  exact HasCompactSupport.of_support_subset_isCompact (hK.cthickening (r := 1))
    (hφ.trans (Metric.thickening_subset_cthickening 1 K))

private lemma exists_smooth_cutoff_one_on {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {K : Set G} (hK : IsCompact K) :
    ∃ χ : G → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x ∈ K, χ x = 1) ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) := by
  obtain ⟨χ, hmd, hrange, hsupp, heq1⟩ :=
    exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, G) (n := (⊤ : ℕ∞))
      Metric.isOpen_thickening hK.isClosed (Metric.self_subset_thickening zero_lt_one K)
  refine ⟨χ, contMDiff_iff_contDiff.mp hmd, ?_, ?_, ?_⟩
  · exact hasCompactSupport_of_support_subset_thickening hK hsupp.subset
  · intro x hx
    exact (heq1 x).1 hx
  · intro x
    have hx : χ x ∈ Icc (0 : ℝ) 1 := hrange ⟨x, rfl⟩
    exact hx

/-- Tensor products of smooth compactly supported
tests determine a locally integrable function. -/
theorem ae_eq_zero_of_integral_tensor_smul_eq_zero
    (H : E × F → V) (hH : LocallyIntegrable H (μ.prod ν))
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ g : F → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        ∫ p, (f p.1 * g p.2) • H p ∂(μ.prod ν) = 0) :
    ∀ᵐ p ∂(μ.prod ν), H p = 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hH (fun Ψ hΨ_diff hΨ_supp => ?_)
  set K₁ : Set E := Prod.fst '' tsupport Ψ
  set K₂ : Set F := Prod.snd '' tsupport Ψ
  have hK₁ : IsCompact K₁ := hΨ_supp.isCompact.image continuous_fst
  have hK₂ : IsCompact K₂ := hΨ_supp.isCompact.image continuous_snd
  obtain ⟨χ, hχ_diff, hχ_supp, hχ_one, hχ_bounds⟩ := exists_smooth_cutoff_one_on hK₁
  obtain ⟨χ', hχ'_diff, hχ'_supp, hχ'_one, hχ'_bounds⟩ := exists_smooth_cutoff_one_on hK₂
  let cut : E × F → ℝ := fun p => χ p.1 * χ' p.2
  have hcut_cont : Continuous cut :=
    (hχ_diff.continuous.comp continuous_fst).mul (hχ'_diff.continuous.comp continuous_snd)
  let Q : Set (E × F) := tsupport χ ×ˢ tsupport χ'
  have hQ : IsCompact Q := hχ_supp.isCompact.prod hχ'_supp.isCompact
  have hcut_supp : HasCompactSupport cut := by
    have hsub : Function.support cut ⊆ Q := by
      intro p hp
      simp only [Function.mem_support, cut, mul_ne_zero_iff] at hp
      exact ⟨subset_closure hp.1, subset_closure hp.2⟩
    exact hQ.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal hsub ((isClosed_tsupport χ).prod (isClosed_tsupport χ')))
  have hcut_zero_of_not_mem : ∀ p ∉ Q, cut p = 0 := by
    intro p hp
    simp only [Q, mem_prod, not_and] at hp
    by_cases h1 : p.1 ∈ tsupport χ
    · have h2 : p.2 ∉ tsupport χ' := hp h1
      have hχ'0 : χ' p.2 = 0 := by
        by_contra hne
        exact h2 (subset_closure hne)
      simp [cut, hχ'0]
    · have hχ0 : χ p.1 = 0 := by
        by_contra hne
        exact h1 (subset_closure hne)
      simp [cut, hχ0]
  have hcut_nonneg : ∀ p, 0 ≤ cut p := fun p =>
    mul_nonneg (hχ_bounds p.1).1 (hχ'_bounds p.2).1
  have hcut_le_one : ∀ p, cut p ≤ 1 := fun p => by
    have h1 := hχ_bounds p.1
    have h2 := hχ'_bounds p.2
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hΨ_cut : (fun p => cut p * Ψ p) = Ψ := by
    ext p
    by_cases hp : p ∈ tsupport Ψ
    · have hp1 : p.1 ∈ K₁ := ⟨p, hp, rfl⟩
      have hp2 : p.2 ∈ K₂ := ⟨p, hp, rfl⟩
      simp [cut, hχ_one p.1 hp1, hχ'_one p.2 hp2]
    · have hΨ0 : Ψ p = 0 := by
        by_contra hne
        exact hp (subset_closure hne)
      simp [hΨ0]
  let S : Set C(E × F, ℝ) :=
    {k | ∃ (f : E → ℝ) (g : F → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g),
      k = ⟨fun p => f p.1 * g p.2,
        (hf.continuous.comp continuous_fst).mul (hg.continuous.comp continuous_snd)⟩}
  let A : Subalgebra ℝ C(E × F, ℝ) := Algebra.adjoin ℝ S
  have hA_sep : A.SeparatesPoints := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hne
    by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ y₂ := fun h => hne (by simp [hx, h])
      obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hy
      let k : C(E × F, ℝ) :=
        ⟨fun p => (1 : ℝ) * ℓ p.2, continuous_const.mul (ℓ.continuous.comp continuous_snd)⟩
      have hk_mem : k ∈ A := Algebra.subset_adjoin
        (show k ∈ S from ⟨fun _ => 1, ℓ, contDiff_const, ℓ.contDiff, rfl⟩)
      exact ⟨⇑k, ⟨k, hk_mem, rfl⟩, by simpa [k] using hℓ⟩
    · obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hx
      let k : C(E × F, ℝ) :=
        ⟨fun p => ℓ p.1 * (1 : ℝ), (ℓ.continuous.comp continuous_fst).mul continuous_const⟩
      have hk_mem : k ∈ A := Algebra.subset_adjoin
        (show k ∈ S from ⟨ℓ, fun _ => 1, ℓ.contDiff, contDiff_const, rfl⟩)
      exact ⟨⇑k, ⟨k, hk_mem, rfl⟩, by simpa [k] using hℓ⟩
  have hT_mem : ∀ k ∈ S, ∫ p, (cut p * k p) • H p ∂(μ.prod ν) = 0 := by
    rintro k ⟨f, g, hf_diff, hg_diff, rfl⟩
    have hf₁_diff : ContDiff ℝ ∞ (fun x => χ x * f x) := hχ_diff.mul hf_diff
    have hg₁_diff : ContDiff ℝ ∞ (fun y => χ' y * g y) := hχ'_diff.mul hg_diff
    have hf₁_supp : HasCompactSupport (fun x => χ x * f x) := hχ_supp.mul_right
    have hg₁_supp : HasCompactSupport (fun y => χ' y * g y) := hχ'_supp.mul_right
    have h0 := h (fun x => χ x * f x) hf₁_diff hf₁_supp (fun y => χ' y * g y) hg₁_diff hg₁_supp
    have hfun : (fun p : E × F => ((χ p.1 * f p.1) * (χ' p.2 * g p.2)) • H p) =
        fun p => (cut p * (f p.1 * g p.2)) • H p := by
      ext p
      congr 1
      simp only [cut]
      ring
    simpa [hfun] using h0
  have hT_sub : ∀ a ∈ A, ∫ p, (cut p * a p) • H p ∂(μ.prod ν) = 0 := by
    intro a ha
    -- products of tensors are tensors, so the monoid closure of `S` is `S` itself
    let M : Submonoid C(E × F, ℝ) :=
      { carrier := S
        mul_mem' := by
          rintro _ _ ⟨f, g, hf, hg, rfl⟩ ⟨f', g', hf', hg', rfl⟩
          refine ⟨fun x => f x * f' x, fun y => g y * g' y, hf.mul hf', hg.mul hg', ?_⟩
          ext p
          simp only [ContinuousMap.mul_apply, ContinuousMap.coe_mk]
          ring
        one_mem' := ⟨fun _ => 1, fun _ => 1, contDiff_const, contDiff_const, by ext p; simp⟩ }
    have hclos : (Submonoid.closure S : Set C(E × F, ℝ)) ⊆ S :=
      (Submonoid.closure_le (S := M)).mpr (fun x hx => hx)
    have ha_span0 : a ∈ Submodule.span ℝ (Submonoid.closure S : Set C(E × F, ℝ)) := by
      rw [← Algebra.adjoin_eq_span]
      exact ha
    have ha_span : a ∈ Submodule.span ℝ S := Submodule.span_mono hclos ha_span0
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha_span
    · exact hT_mem
    · simp
    · intro x y _ _ hx hy
      have h1 : (fun p => cut p * (x + y) p) = fun p => cut p * x p + cut p * y p := by
        ext p
        simp [mul_add]
      have hint_x : Integrable (fun p => (cut p * x p) • H p) (μ.prod ν) :=
        hH.integrable_smul_left_of_hasCompactSupport (hcut_cont.mul x.continuous)
          (hcut_supp.mul_right)
      have hint_y : Integrable (fun p => (cut p * y p) • H p) (μ.prod ν) :=
        hH.integrable_smul_left_of_hasCompactSupport (hcut_cont.mul y.continuous)
          (hcut_supp.mul_right)
      rw [show (fun p => (cut p * (x + y) p) • H p) =
          (fun p => (cut p * x p) • H p + (cut p * y p) • H p) by
        ext p
        simp [mul_add, add_smul]]
      rw [integral_add hint_x hint_y, hx, hy, add_zero]
    · intro r x _ hx
      have hint_x : Integrable (fun p => (cut p * x p) • H p) (μ.prod ν) :=
        hH.integrable_smul_left_of_hasCompactSupport (hcut_cont.mul x.continuous)
          (hcut_supp.mul_right)
      rw [show (fun p => (cut p * (r • x) p) • H p) =
          fun p => r • ((cut p * x p) • H p) by
        ext p
        simp only [ContinuousMap.smul_apply, smul_eq_mul]
        rw [← mul_smul]
        congr 1
        ring]
      rw [integral_smul, hx, smul_zero]
  let C : ℝ := ∫ p in Q, ‖H p‖ ∂(μ.prod ν)
  have hH_intQ : IntegrableOn H Q (μ.prod ν) := hH.integrableOn_isCompact hQ
  have hnorm_intQ : IntegrableOn (fun p => ‖H p‖) Q (μ.prod ν) := hH_intQ.norm
  have hC_nonneg : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  have hnorm_le_all : ∀ ε : ℝ, 0 < ε → ‖∫ p, Ψ p • H p ∂(μ.prod ν)‖ ≤ ε * C := by
    intro ε hε
    obtain ⟨a, ha_mem, ha_approx⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
        hA_sep ⟨Ψ, hΨ_diff.continuous⟩ hQ hε
    have hint_a : Integrable (fun p => (cut p * a p) • H p) (μ.prod ν) :=
      hH.integrable_smul_left_of_hasCompactSupport (hcut_cont.mul a.continuous)
        (hcut_supp.mul_right)
    have hint_diff : Integrable (fun p => (cut p * (Ψ p - a p)) • H p) (μ.prod ν) :=
      hH.integrable_smul_left_of_hasCompactSupport
        (hcut_cont.mul (hΨ_diff.continuous.sub a.continuous)) (hcut_supp.mul_right)
    have heq_int : ∫ p, Ψ p • H p ∂(μ.prod ν) =
        ∫ p, (cut p * (Ψ p - a p)) • H p ∂(μ.prod ν) := by
      have hdecomp : ∀ p, Ψ p • H p =
          (cut p * a p) • H p + (cut p * (Ψ p - a p)) • H p := by
        intro p
        have e : cut p * a p + cut p * (Ψ p - a p) = Ψ p := by
          linarith [show cut p * Ψ p = Ψ p from congr_fun hΨ_cut p]
        rw [← add_smul, e]
      rw [integral_congr_ae (ae_of_all _ hdecomp), integral_add hint_a hint_diff,
        hT_sub a ha_mem, zero_add]
    have hset_int : ∫ p, (cut p * (Ψ p - a p)) • H p ∂(μ.prod ν) =
        ∫ p in Q, (cut p * (Ψ p - a p)) • H p ∂(μ.prod ν) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => ?_)).symm
      simp [hcut_zero_of_not_mem p hp]
    rw [heq_int, hset_int]
    calc
      ‖∫ p in Q, (cut p * (Ψ p - a p)) • H p ∂(μ.prod ν)‖
          ≤ ∫ p in Q, ‖(cut p * (Ψ p - a p)) • H p‖ ∂(μ.prod ν) :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ p in Q, ε * ‖H p‖ ∂(μ.prod ν) := by
        refine setIntegral_mono_on hint_diff.norm.integrableOn (hnorm_intQ.const_mul ε) hQ.isClosed.measurableSet ?_
        intro p hp
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hcut_nonneg p)]
        have h1 : cut p ≤ 1 := hcut_le_one p
        have h2 : |Ψ p - a p| ≤ ε := by
          have habs := ha_approx p hp
          rw [Real.norm_eq_abs, abs_sub_comm] at habs
          exact habs.le
        have h3 : 0 ≤ ‖H p‖ := norm_nonneg _
        calc
          cut p * |Ψ p - a p| * ‖H p‖ ≤ 1 * ε * ‖H p‖ := by
            gcongr
          _ = ε * ‖H p‖ := by ring
      _ = ε * C := integral_const_mul ε _
  have hint_eq_zero : ∫ p, Ψ p • H p ∂(μ.prod ν) = 0 := by
    by_contra hne
    have hpos : 0 < ‖∫ p, Ψ p • H p ∂(μ.prod ν)‖ := norm_pos_iff.mpr hne
    have hdenom : 0 < C + 1 := by linarith
    let ε : ℝ := ‖∫ p, Ψ p • H p ∂(μ.prod ν)‖ / (C + 1)
    have hε : 0 < ε := div_pos hpos hdenom
    have hbound := hnorm_le_all ε hε
    have hlt : ε * C < ‖∫ p, Ψ p • H p ∂(μ.prod ν)‖ := by
      have h1 : ε * C = ‖∫ p, Ψ p • H p ∂(μ.prod ν)‖ * (C / (C + 1)) := by
        simp [ε, div_mul_eq_mul_div, mul_div_assoc]
      rw [h1]
      exact mul_lt_of_lt_one_right hpos (div_lt_one hdenom |>.mpr (by linarith))
    linarith
  exact hint_eq_zero

end B3c


namespace C3

open MeasureTheory

variable {E F V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {μ : Measure E} {ν : Measure F} [SFinite μ] [SFinite ν]

/-- If the smooth tensor tests annihilate a locally integrable `H`, then every real weight
`φ` on the product annihilates `H` (product integral). -/
theorem integral_smul_eq_zero_of_tensor
    (H : E × F → V) (hH : LocallyIntegrable H (μ.prod ν))
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ g : F → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        ∫ p, (f p.1 * g p.2) • H p ∂(μ.prod ν) = 0)
    (φ : E × F → ℝ) :
    ∫ p, φ p • H p ∂(μ.prod ν) = 0 := by
  have hz := B3c.ae_eq_zero_of_integral_tensor_smul_eq_zero H hH h
  exact integral_eq_zero_of_ae (by filter_upwards [hz] with p hp; simp [hp])

/-- If the smooth tensor tests annihilate a locally integrable `H`, then the ITERATED integral
`∫ x, ∫ y, (f x * g y) • H (x, y)` vanishes for all real `f`, `g`; in particular for continuous
compactly supported tests. -/
theorem iterated_integral_eq_zero_of_tensor
    (H : E × F → V) (hH : LocallyIntegrable H (μ.prod ν))
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ g : F → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        ∫ p, (f p.1 * g p.2) • H p ∂(μ.prod ν) = 0)
    (f : E → ℝ) (g : F → ℝ) :
    ∫ x, ∫ y, (f x * g y) • H (x, y) ∂ν ∂μ = 0 := by
  have hz := B3c.ae_eq_zero_of_integral_tensor_smul_eq_zero H hH h
  have h2 : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, H (x, y) = 0 := Measure.ae_ae_of_ae_prod hz
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h2] with x hx
  exact integral_eq_zero_of_ae (by filter_upwards [hx] with y hy; simp [hy])

/-- Special case in the form used downstream: continuous compactly supported tests. -/
theorem iterated_integral_eq_zero_of_tensor_continuous
    (H : E × F → V) (hH : LocallyIntegrable H (μ.prod ν))
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ g : F → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        ∫ p, (f p.1 * g p.2) • H p ∂(μ.prod ν) = 0)
    (f : E → ℝ) (_hf : Continuous f) (_hfc : HasCompactSupport f)
    (g : F → ℝ) (_hg : Continuous g) (_hgc : HasCompactSupport g) :
    ∫ x, ∫ y, (f x * g y) • H (x, y) ∂ν ∂μ = 0 :=
  iterated_integral_eq_zero_of_tensor H hH h f g

end C3

#print axioms B3c.ae_eq_zero_of_integral_tensor_smul_eq_zero
#print axioms C3.integral_smul_eq_zero_of_tensor
#print axioms C3.iterated_integral_eq_zero_of_tensor
#print axioms C3.iterated_integral_eq_zero_of_tensor_continuous
