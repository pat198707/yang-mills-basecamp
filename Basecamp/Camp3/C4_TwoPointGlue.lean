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

#print axioms C4zr.measurePreserving_shuffle
#print axioms C4zr.integral_regroup
#print axioms C4zf.integral_eq_smeared_pairing
