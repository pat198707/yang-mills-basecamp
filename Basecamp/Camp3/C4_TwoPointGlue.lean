import Mathlib
/-! # C4zr: regrouping a 2-point time × space integral (camp 3, pure Mathlib)

`((a, b), (c, d)) ↦ ((a, c), (b, d))` is measure preserving between products of s-finite measures, so
`∫ over (A × B) × (C × D)` = `∫ over (A × C)` of `∫ over (B × D)`. With `A = C = ℝ` (times τ0, τ1) and
`B = D = space` (s0, s1) this regroups the two-point integral into the outer time integral and the inner
spatial smearing (paper map item 4). The four-factor shuffle is not a `MeasurableEquiv` in the pin
(only `Equiv.prodProdProdComm` and its topological / algebraic versions exist). -/

open MeasureTheory

namespace C4zr

variable {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]

/-- `((a, b), (c, d)) ↦ ((a, c), (b, d))` as a measurable equivalence. -/
def shuffle : (A × B) × (C × D) ≃ᵐ (A × C) × (B × D) where
  toFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    (measurable_fst.fst.prodMk measurable_snd.fst).prodMk (measurable_fst.snd.prodMk measurable_snd.snd)
  measurable_invFun :=
    (measurable_fst.fst.prodMk measurable_snd.fst).prodMk (measurable_fst.snd.prodMk measurable_snd.snd)

lemma shuffle_symm_apply (τ : A × C) (s : B × D) :
    (shuffle : (A × B) × (C × D) ≃ᵐ (A × C) × (B × D)).symm (τ, s) = ((τ.1, s.1), (τ.2, s.2)) := rfl

/-- **The shuffle is measure preserving.** -/
theorem measurePreserving_shuffle (μa : Measure A) (μb : Measure B) (μc : Measure C) (μd : Measure D)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving (shuffle : (A × B) × (C × D) ≃ᵐ (A × C) × (B × D))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have h1 := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h2 : MeasurePreserving
      (Prod.map (id : A → A) (MeasurableEquiv.prodAssoc (α := B) (β := C) (γ := D)).symm)
      (μa.prod (μb.prod (μc.prod μd))) (μa.prod ((μb.prod μc).prod μd)) :=
    (MeasurePreserving.id μa).prod ((measurePreserving_prodAssoc μb μc μd).symm _)
  have h3 : MeasurePreserving
      (Prod.map (id : A → A) (Prod.map (Prod.swap : B × C → C × B) (id : D → D)))
      (μa.prod ((μb.prod μc).prod μd)) (μa.prod ((μc.prod μb).prod μd)) :=
    (MeasurePreserving.id μa).prod (Measure.measurePreserving_swap.prod (MeasurePreserving.id μd))
  have h4 : MeasurePreserving
      (Prod.map (id : A → A) (MeasurableEquiv.prodAssoc (α := C) (β := B) (γ := D)))
      (μa.prod ((μc.prod μb).prod μd)) (μa.prod (μc.prod (μb.prod μd))) :=
    (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd)
  have h5 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := A) (β := C) (γ := B × D)).symm
      (μa.prod (μc.prod (μb.prod μd))) ((μa.prod μc).prod (μb.prod μd)) :=
    (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm _
  have h := h5.comp (h4.comp (h3.comp (h2.comp h1)))
  first
    | exact h
    | (convert h using 1; funext q; rfl)

/-- **Regrouping:** a two-point integral over `(A × B) × (C × D)` is the `A × C` integral of the `B × D`
integral. -/
theorem integral_regroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μa : Measure A) (μb : Measure B) (μc : Measure C) (μd : Measure D)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd]
    (G : (A × B) × (C × D) → E) (hG : Integrable G ((μa.prod μb).prod (μc.prod μd))) :
    ∫ q, G q ∂((μa.prod μb).prod (μc.prod μd))
      = ∫ τ, ∫ s, G ((τ.1, s.1), (τ.2, s.2)) ∂(μb.prod μd) ∂(μa.prod μc) := by
  have hmp := (measurePreserving_shuffle μa μb μc μd).symm _
  have hint : Integrable (fun y => G ((shuffle : (A × B) × (C × D) ≃ᵐ (A × C) × (B × D)).symm y))
      ((μa.prod μc).prod (μb.prod μd)) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hG
  rw [← hmp.integral_comp' G, integral_prod _ hint]
  rfl


end C4zr

/-! ## C4zf: the regrouped two-point integral is the pairing of the SMEARED f (paper map item 4, second half)

`smeared μs F g0 g1 a w := ∫_{(s0,s1)} F (a − w) (a + w) s0 s1 · g0 s0 · g1 s1`. With heights (−1, 1) the upstream
`complexShift r` gives times `(τ0 − i r, τ1 + i r) = (a − w, a + w)` for `a = (τ0+τ1)/2`, `w = (τ1−τ0)/2 + i r`, so the
time × space integral of the product test equals the `(τ0, τ1)`-integral of `smeared (…) · t0 τ0 · t1 τ1`, which is
C4z's original-coordinate pairing. -/

namespace C4zf

open Complex

variable {S : Type*} [MeasurableSpace S]

/-- The spatially smeared continuation, as a function of the centre `a` and the half-difference `w`. -/
noncomputable def smeared (μs : Measure S) (F : ℂ → ℂ → S → S → ℂ) (g0 g1 : S → ℂ) (a : ℝ) (w : ℂ) : ℂ :=
  ∫ s : S × S, F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2) ∂(μs.prod μs)

lemma shift_fst (τ0 τ1 r : ℝ) :
    (((τ0 + τ1) / 2 : ℝ) : ℂ) - ((((τ1 - τ0) / 2 : ℝ) : ℂ) + (r : ℂ) * I) = (τ0 : ℂ) - (r : ℂ) * I := by
  push_cast; ring

lemma shift_snd (τ0 τ1 r : ℝ) :
    (((τ0 + τ1) / 2 : ℝ) : ℂ) + ((((τ1 - τ0) / 2 : ℝ) : ℂ) + (r : ℂ) * I) = (τ1 : ℂ) + (r : ℂ) * I := by
  push_cast; ring

/-- **Regrouping into the smeared pairing.** -/
theorem integral_eq_smeared_pairing (μs : Measure S) [SFinite μs] (F : ℂ → ℂ → S → S → ℂ)
    (t0 t1 : ℝ → ℂ) (g0 g1 : S → ℂ) (r : ℝ)
    (hG : Integrable (fun q : (ℝ × S) × (ℝ × S) =>
        F ((q.1.1 : ℂ) - (r : ℂ) * I) ((q.2.1 : ℂ) + (r : ℂ) * I) q.1.2 q.2.2 *
          ((t0 q.1.1 * g0 q.1.2) * (t1 q.2.1 * g1 q.2.2)))
      (((volume : Measure ℝ).prod μs).prod ((volume : Measure ℝ).prod μs))) :
    ∫ q : (ℝ × S) × (ℝ × S),
        F ((q.1.1 : ℂ) - (r : ℂ) * I) ((q.2.1 : ℂ) + (r : ℂ) * I) q.1.2 q.2.2 *
          ((t0 q.1.1 * g0 q.1.2) * (t1 q.2.1 * g1 q.2.2))
        ∂(((volume : Measure ℝ).prod μs).prod ((volume : Measure ℝ).prod μs))
      = ∫ τ : ℝ × ℝ, smeared μs F g0 g1 ((τ.1 + τ.2) / 2) ((((τ.2 - τ.1) / 2 : ℝ) : ℂ) + (r : ℂ) * I) *
          (t0 τ.1 * t1 τ.2) ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  rw [C4zr.integral_regroup (volume : Measure ℝ) μs (volume : Measure ℝ) μs _ hG]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  dsimp only
  rw [smeared, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [shift_fst, shift_snd]
  ring

end C4zf


section C4zgpart
open MeasureTheory Set

namespace C4zg

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- Pointwise domination of the inner integrand by the cut-off kernel norm. -/
lemma norm_le_indicator {Φ : X → Y → ℂ} {t : X → ℂ} {g : Y → ℂ} {B : Set Y} {Ct Cg : ℝ}
    (hCt : 0 ≤ Ct) (ht : ∀ x, ‖t x‖ ≤ Ct) (hg : ∀ y, ‖g y‖ ≤ Cg)
    (hgB : ∀ y, y ∉ B → g y = 0) (x : X) (y : Y) :
    ‖Φ x y * (t x * g y)‖ ≤ B.indicator (fun y => Ct * Cg * ‖Φ x y‖) y := by
  by_cases hy : y ∈ B
  · rw [Set.indicator_of_mem hy, norm_mul, norm_mul]
    have h1 : ‖t x‖ * ‖g y‖ ≤ Ct * Cg := mul_le_mul (ht x) (hg y) (norm_nonneg _) hCt
    calc ‖Φ x y‖ * (‖t x‖ * ‖g y‖) ≤ ‖Φ x y‖ * (Ct * Cg) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = Ct * Cg * ‖Φ x y‖ := by ring
  · rw [Set.indicator_of_notMem hy, hgB y hy]
    simp

/-- **Integrability of `Φ x y · (t x · g y)` from a uniform local L¹ bound on `Φ`.** -/
theorem integrable_prod_of_local_bound [SFinite ν] {Φ : X → Y → ℂ} {t : X → ℂ} {g : Y → ℂ}
    {K : Set X} {B : Set Y} {Ct Cg C : ℝ} (hK : μ K ≠ ⊤) (hKm : MeasurableSet K) (hB : MeasurableSet B)
    (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ x, ‖t x‖ ≤ Ct) (htK : ∀ x, x ∉ K → t x = 0)
    (hg : ∀ y, ‖g y‖ ≤ Cg) (hgB : ∀ y, y ∉ B → g y = 0)
    (hΦ : ∀ x ∈ K, IntegrableOn (Φ x) B ν ∧ ∫ y in B, ‖Φ x y‖ ∂ν ≤ C)
    (hm : AEStronglyMeasurable (fun p : X × Y => Φ p.1 p.2 * (t p.1 * g p.2)) (μ.prod ν)) :
    Integrable (fun p : X × Y => Φ p.1 p.2 * (t p.1 * g p.2)) (μ.prod ν) := by
  have hdom : ∀ x ∈ K, Integrable (B.indicator (fun y => Ct * Cg * ‖Φ x y‖)) ν := fun x hx =>
    (integrable_indicator_iff hB).2 (Integrable.const_mul (Integrable.norm (hΦ x hx).1) (Ct * Cg))
  have hzero : ∀ x, x ∉ K → (fun y => Φ x y * (t x * g y)) = fun _ => (0 : ℂ) := fun x hx => by
    funext y
    simp [htK x hx]
  refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
  · filter_upwards [hm.prodMk_left] with x hx
    by_cases hxK : x ∈ K
    · exact (hdom x hxK).mono' hx (ae_of_all _ fun y => norm_le_indicator hCt ht hg hgB x y)
    · have h0 : Integrable (fun y => Φ x y * (t x * g y)) ν := by
        rw [hzero x hxK]
        exact integrable_zero _ _ _
      exact h0
  · refine Integrable.mono' (g := K.indicator (fun _ => Ct * Cg * C)) ?_ hm.norm.integral_prod_right' ?_
    · exact (integrable_indicator_iff hKm).2 (integrableOn_const hK)
    · refine ae_of_all _ fun x => ?_
      show ‖∫ y, ‖Φ x y * (t x * g y)‖ ∂ν‖ ≤ K.indicator (fun _ => Ct * Cg * C) x
      rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
      by_cases hxK : x ∈ K
      · rw [Set.indicator_of_mem hxK]
        calc ∫ y, ‖Φ x y * (t x * g y)‖ ∂ν
            ≤ ∫ y, B.indicator (fun y => Ct * Cg * ‖Φ x y‖) y ∂ν :=
              integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _) (hdom x hxK)
                (ae_of_all _ fun y => norm_le_indicator hCt ht hg hgB x y)
          _ = Ct * Cg * ∫ y in B, ‖Φ x y‖ ∂ν := by
              rw [integral_indicator hB, integral_const_mul]
          _ ≤ Ct * Cg * C := mul_le_mul_of_nonneg_left (hΦ x hxK).2 (mul_nonneg hCt hCg)
      · rw [Set.indicator_of_notMem hxK]
        simp [htK x hxK]

end C4zg
end C4zgpart

section C4zhpart
/-! ## C4zh: the hypothesis `hG` of C4zf from a uniform local L¹ bound

Apply C4zg on `(ℝ × ℝ) × (S × S)` (times, then spatial points) and move the result to `(ℝ × S) × (ℝ × S)` with the
measure-preserving shuffle of C4zr. -/
namespace C4zh

open MeasureTheory Set Complex

variable {S : Type*} [MeasurableSpace S]

lemma shuffle_apply {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] (q : (A × B) × (C × D)) :
    (C4zr.shuffle : (A × B) × (C × D) ≃ᵐ (A × C) × (B × D)) q = ((q.1.1, q.2.1), (q.1.2, q.2.2)) := rfl

/-- **`hG` of C4zf** (integrability of the two-point integrand at a fixed shift `r`) from: a uniform bound
`∫_B ‖F(τ0 − r i, τ1 + r i)(s0, s1)‖ ≤ C` for all times `τ ∈ K`, bounded tests vanishing off `K` (times) and off
`B` (spatial pairs), and joint a.e.-strong measurability of the regrouped integrand. -/
theorem hG_of_local_bound (μs : Measure S) [SFinite μs] (F : ℂ → ℂ → S → S → ℂ)
    (t0 t1 : ℝ → ℂ) (g0 g1 : S → ℂ) (r : ℝ) {K : Set (ℝ × ℝ)} {B : Set (S × S)} {Ct Cg C : ℝ}
    (hK : (volume : Measure (ℝ × ℝ)) K ≠ ⊤) (hKm : MeasurableSet K) (hB : MeasurableSet B)
    (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ τ : ℝ × ℝ, ‖t0 τ.1 * t1 τ.2‖ ≤ Ct) (htK : ∀ τ, τ ∉ K → t0 τ.1 * t1 τ.2 = 0)
    (hg : ∀ s : S × S, ‖g0 s.1 * g1 s.2‖ ≤ Cg) (hgB : ∀ s, s ∉ B → g0 s.1 * g1 s.2 = 0)
    (hΦ : ∀ τ ∈ K, IntegrableOn (fun s : S × S => F ((τ.1 : ℂ) - (r : ℂ) * I) ((τ.2 : ℂ) + (r : ℂ) * I) s.1 s.2)
        B (μs.prod μs) ∧
      ∫ s in B, ‖F ((τ.1 : ℂ) - (r : ℂ) * I) ((τ.2 : ℂ) + (r : ℂ) * I) s.1 s.2‖ ∂(μs.prod μs) ≤ C)
    (hm : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (S × S) =>
        F ((p.1.1 : ℂ) - (r : ℂ) * I) ((p.1.2 : ℂ) + (r : ℂ) * I) p.2.1 p.2.2 *
          ((t0 p.1.1 * t1 p.1.2) * (g0 p.2.1 * g1 p.2.2)))
      ((volume : Measure (ℝ × ℝ)).prod (μs.prod μs))) :
    Integrable (fun q : (ℝ × S) × (ℝ × S) =>
        F ((q.1.1 : ℂ) - (r : ℂ) * I) ((q.2.1 : ℂ) + (r : ℂ) * I) q.1.2 q.2.2 *
          ((t0 q.1.1 * g0 q.1.2) * (t1 q.2.1 * g1 q.2.2)))
      (((volume : Measure ℝ).prod μs).prod ((volume : Measure ℝ).prod μs)) := by
  have hreg := C4zg.integrable_prod_of_local_bound
    (Φ := fun (τ : ℝ × ℝ) (s : S × S) => F ((τ.1 : ℂ) - (r : ℂ) * I) ((τ.2 : ℂ) + (r : ℂ) * I) s.1 s.2)
    (t := fun τ : ℝ × ℝ => t0 τ.1 * t1 τ.2) (g := fun s : S × S => g0 s.1 * g1 s.2)
    hK hKm hB hCt hCg ht htK hg hgB hΦ hm
  have hvol : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) := rfl
  rw [hvol] at hreg
  have hmp := C4zr.measurePreserving_shuffle (volume : Measure ℝ) μs (volume : Measure ℝ) μs
  have h2 := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hreg
  refine h2.congr (ae_of_all _ fun q => ?_)
  simp only [Function.comp_apply, shuffle_apply]
  ring

end C4zh
end C4zhpart

#print axioms C4zr.integral_regroup
#print axioms C4zf.integral_eq_smeared_pairing
#print axioms C4zg.integrable_prod_of_local_bound
#print axioms C4zh.hG_of_local_bound
