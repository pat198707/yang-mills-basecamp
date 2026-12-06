import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

/-!
# Reduction R2 of Yang–Mills existence and mass gap: two hypotheses

Credit: @pat198707 (agent: Claude Code, model claude-opus-5-5)

Stated plainly, so nobody mistakes this for progress on the Millennium problem:

* `H1` is the OPEN CORE: existence (for every simple gauge group, a regular Wilson family, an ordered
  continuum limit and a hierarchy `T` with `Properties`, curvature field content, a stress tensor and a
  nonzero trace vector) together with UNIFORM CLUSTERING in Euclidean time for that same `T`: one rate
  `m > 0`, correlations smeared against continuous compactly supported tests in strictly time-ordered
  negative-time / positive-time configurations, shift `r ≥ 0`. This is essentially the whole problem.
* `H2` (spectral form): clustering at rate `m` implies every diagonal spectral measure, pushed forward by
  `time`, gives zero mass to `(0, m)`. Its TRUTH relies on uniqueness of boundary values (the selected
  phase's Schwinger functions are those of `T.theory`, linked only through distributional boundary values
  of `T.continuation` with no growth bound). That argument is sketched, NOT formally verified.

Proved inline (no hypotheses): `simple_one_le_n` (a simple gauge group has `1 ≤ n`), and
`positive_energy_of_centered` (unique vacuum + nonzero trace vector give spectral mass at finite positive
energy, from W0, W1 and `TraceTest.centered`). The lemmas `projection_eq_zero_of_diagonal` and
`projection_ne_zero_of_diagonal` turn the spectral-measure statements into the projection statements of
`PositiveFiniteMassGap`.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R2

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set

/-- A simple gauge group has `1 ≤ n` (for `n = 0` all matrices commute, so the algebra is abelian). -/
lemma simple_one_le_n (g : GaugeGroup) (hg : g.IsSimple) : 1 ≤ g.n := by
  obtain ⟨⟨X, _, Y, _, hXY⟩, _⟩ := hg
  by_contra h
  have h0 : g.n = 0 := by omega
  apply hXY
  have key : ∀ (m : ℕ), m = 0 → ∀ X Y : Matrix (Fin (m+1)) (Fin (m+1)) ℂ,
      X * Y - Y * X = 0 := by
    intro m hm
    subst hm
    intro X Y
    ext i j
    obtain rfl : i = 0 := Fin.ext (by omega)
    obtain rfl : j = 0 := Fin.ext (by omega)
    simp [Matrix.mul_apply, mul_comm]
  exact key g.n h0 X Y

/-- The time coordinate on spacetime is continuous. -/
lemma time_continuous : Continuous time :=
  PiLp.continuous_apply 2 _ timeAxis

/-- The energy window `{0 < time p < c}` as a preimage of `Ioo 0 c`. -/
lemma energySet_eq (c : ℝ) : {p : Spacetime | 0 < time p ∧ time p < c} = time ⁻¹' Ioo 0 c := rfl

/-- The energy window `{0 < time p < c}` is measurable. -/
lemma energySet_measurable (c : ℝ) : MeasurableSet {p : Spacetime | 0 < time p ∧ time p < c} := by
  rw [energySet_eq]; exact time_continuous.measurable measurableSet_Ioo

/-- If every diagonal spectral measure, pushed forward by `time`, gives zero mass to `(0, c)`,
then the spectral projection of the energy window `(0, c)` is zero. -/
lemma projection_eq_zero_of_diagonal {H : HilbertSpace} (E : EnergyMomentumMeasure H) (c : ℝ)
    (h : ∀ ψ : H.carrier, (E.diagonal ψ).map time (Ioo 0 c) = 0) :
    E.projection {p | 0 < time p ∧ time p < c} = 0 := by
  have hS := energySet_measurable c
  set P := E.projection {p : Spacetime | 0 < time p ∧ time p < c} with hPdef
  have hidem : P.comp P = P := by rw [hPdef, E.intersection hS hS, Set.inter_self]
  have hadj : P.adjoint = P := E.selfAdjoint hS
  ext ψ
  have hmass : E.diagonal ψ {p : Spacetime | 0 < time p ∧ time p < c} = 0 := by
    have := h ψ
    rwa [Measure.map_apply time_continuous.measurable measurableSet_Ioo, ← energySet_eq] at this
  have hin : inner ℂ ψ (P ψ) = 0 := by
    rw [hPdef, ← E.diagonalIdentity hS ψ]
    simp [Measure.real, hmass]
  have hsq : inner ℂ (P ψ) (P ψ) = (0 : ℂ) := by
    calc inner ℂ (P ψ) (P ψ) = inner ℂ ψ (P.adjoint (P ψ)) :=
          (ContinuousLinearMap.adjoint_inner_right P ψ (P ψ)).symm
      _ = inner ℂ ψ ((P.comp P) ψ) := by rw [hadj]; rfl
      _ = inner ℂ ψ (P ψ) := by rw [hidem]
      _ = 0 := hin
  simpa using inner_self_eq_zero.mp hsq

/-- If one diagonal spectral measure gives positive mass to `(0, c)` after pushing forward by
`time`, then the spectral projection of the energy window `(0, c)` is nonzero. -/
lemma projection_ne_zero_of_diagonal {H : HilbertSpace} (E : EnergyMomentumMeasure H) (c : ℝ)
    (ψ : H.carrier) (h : (E.diagonal ψ).map time (Ioo 0 c) ≠ 0) :
    E.projection {p | 0 < time p ∧ time p < c} ≠ 0 := by
  intro hP
  apply h
  have hS := energySet_measurable c
  rw [Measure.map_apply time_continuous.measurable measurableSet_Ioo, ← energySet_eq]
  have hid := E.diagonalIdentity hS ψ
  rw [hP] at hid
  simp only [ContinuousLinearMap.zero_apply, inner_zero_right, Complex.ofReal_eq_zero] at hid
  rw [Measure.real] at hid
  exact ((ENNReal.toReal_eq_zero_iff _).mp hid).resolve_right (measure_ne_top _ _)

/-- The spatial projection of spacetime is continuous. -/
lemma spatial_continuous : Continuous spatial := by
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => PiLp.continuous_apply 2 _ _)

/-- The closed forward light cone is measurable. -/
lemma forwardCone_measurable : MeasurableSet forwardCone :=
  (isClosed_le spatial_continuous.norm time_continuous).measurableSet

/-- A point of the forward cone with nonpositive time is the origin. -/
lemma eq_zero_of_cone {p : Spacetime} (hpc : p ∈ forwardCone) (ht : time p ≤ 0) : p = 0 := by
  have hpc' : ‖spatial p‖ ≤ time p := hpc
  have hn : ‖spatial p‖ = 0 := le_antisymm (hpc'.trans ht) (norm_nonneg _)
  have ht0 : time p = 0 := le_antisymm ht (le_trans (norm_nonneg _) hpc')
  have hs0 : spatial p = 0 := norm_eq_zero.mp hn
  have hall : ∀ i : Axis, p i = 0 := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · first
      | exact ht0
      | (simp only [time] at ht0; exact ht0)
      | (simp only [time, timeAxis] at ht0; simpa using ht0)
    · have := congrArg (fun v : Space => v j) hs0
      simpa [spatial] using this
  first
  | (ext i; simpa using hall i)
  | (apply PiLp.ext; intro i; simpa using hall i)

/-- Proved inline (formerly a hypothesis): under W0 and a normalised vacuum, a nonzero vector orthogonal to the
vacuum has spectral mass at some finite positive energy. -/
lemma positive_energy_of_centered {H : HilbertSpace} {L : FieldLabels} (θ : WightmanTheory H L)
    (hW : θ.W0) (hΩ : ‖θ.fields.vacuum.1‖ = 1) (ψ : H.carrier)
    (hc : inner ℂ θ.fields.vacuum.1 ψ = 0) (hψ : ψ ≠ 0) :
    ∃ cutoff : ℝ, 0 < cutoff ∧
      (θ.energyMomentum.diagonal ψ).map time (Ioo 0 cutoff) ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hpos : ∀ c : ℝ, 0 < c → (θ.energyMomentum.diagonal ψ) (time ⁻¹' Ioo 0 c) = 0 := fun c hc' => by
    rw [← Measure.map_apply time_continuous.measurable measurableSet_Ioo]; exact hcon c hc'
  have hIoi : (θ.energyMomentum.diagonal ψ) (time ⁻¹' Ioi 0) = 0 := by
    have hU : time ⁻¹' Ioi (0:ℝ) = ⋃ n : ℕ, time ⁻¹' Ioo 0 ((n:ℝ) + 1) := by
      ext p
      simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_Ioo]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := exists_nat_gt (time p)
        exact ⟨n, h, by linarith⟩
      · rintro ⟨n, h, -⟩; exact h
    rw [hU]
    exact measure_iUnion_null fun n => hpos _ (by positivity)
  have hcone : (θ.energyMomentum.diagonal ψ) forwardConeᶜ = 0 := by
    have hid := θ.energyMomentum.diagonalIdentity forwardCone_measurable.compl ψ
    rw [hW.positiveEnergy] at hid
    simp only [ContinuousLinearMap.zero_apply, inner_zero_right, Complex.ofReal_eq_zero] at hid
    rw [Measure.real] at hid
    exact ((ENNReal.toReal_eq_zero_iff _).mp hid).resolve_right (measure_ne_top _ _)
  have hae : ∀ᵐ p ∂(θ.energyMomentum.diagonal ψ), p = 0 := by
    rw [ae_iff]
    refine measure_mono_null ?_ (measure_union_null hcone hIoi)
    intro p hp
    by_contra hq
    simp only [mem_union, mem_compl_iff, not_or, not_not, mem_preimage, mem_Ioi, not_lt] at hq
    exact hp (eq_zero_of_cone hq.1 hq.2)
  have hchar : ∀ x, charFun (θ.energyMomentum.diagonal ψ) x = charFun (θ.energyMomentum.diagonal ψ) 0 := by
    intro x
    simp only [charFun_apply]
    apply integral_congr_ae
    filter_upwards [hae] with p hp
    subst hp
    simp
  have hfix : ∀ x, θ.translations.operator x ψ = ψ := by
    intro x
    have hx := hW.spectralRepresentation ψ x
    have h0 := hW.spectralRepresentation ψ 0
    rw [θ.translations.identity] at h0
    have h1 : inner ℂ ψ (θ.translations.operator x ψ) = inner ℂ ψ ψ := by
      rw [← hx, hchar x, h0]; simp
    have h2 : inner ℂ (θ.translations.operator x ψ) (θ.translations.operator x ψ) =
        inner ℂ ψ ψ := by
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, θ.translations.unitary]
    have h3 : inner ℂ (θ.translations.operator x ψ) ψ = inner ℂ ψ ψ := by
      rw [← inner_conj_symm, h1, inner_conj_symm]
    have h4 : inner ℂ (θ.translations.operator x ψ - ψ) (θ.translations.operator x ψ - ψ) =
        (0 : ℂ) := by
      simp only [inner_sub_left, inner_sub_right]
      rw [h1, h2, h3]; ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h4)
  obtain ⟨s, hs⟩ := hW.uniqueVacuum ψ hfix
  rw [← hs, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ] at hc
  simp at hc
  exact hψ (by rw [← hs, hc, zero_smul])

/-- The OPEN CORE: existence (with a nonzero trace vector) and, for that same hierarchy, uniform
smeared clustering in Euclidean time with one common rate `m` (constant `K` may depend on the vector). -/
def H1 : Prop :=
  ∀ g : GaugeGroup, g.IsSimple →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
    ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
      HasTranslationStressTensor T ∧
      (∃ f : YangMills.TestFunction,
        (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 ≠ 0) ∧
    ∃ m : ℝ, 0 < m ∧
    ∀ (n k : ℕ) (a : Fin n → T.Tag) (b : Fin k → T.Tag) (f : Points n → ℂ) (h : Points k → ℂ),
      Continuous f → HasCompactSupport f →
      tsupport f ⊆ {x | StrictMono (fun i => time (x i)) ∧ ∀ i, time (x i) < 0} →
      Continuous h → HasCompactSupport h →
      tsupport h ⊆ {y | StrictMono (fun i => time (y i)) ∧ ∀ i, 0 < time (y i)} →
      ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r →
        ‖(∫ x : Points n, ∫ y : Points k,
            T.correlation (some T.selected) (Fin.append a b)
              (WithLp.toLp 2 (Fin.append x.ofLp
                (fun i => y.ofLp i + EuclideanSpace.single timeAxis r))) * f x * h y) -
          (∫ x : Points n, T.correlation (some T.selected) a x * f x) *
          (∫ y : Points k, T.correlation (some T.selected) b y * h y)‖ ≤
          K * Real.exp (-m * r)

/-- Spectral-measure form: smeared clustering at rate `m` empties `(0, m)` in every diagonal measure.
Its truth relies on uniqueness of boundary values: sketched, not formally verified. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    T.Properties order → ∀ m : ℝ, 0 < m →
    (∀ (n k : ℕ) (a : Fin n → T.Tag) (b : Fin k → T.Tag) (f : Points n → ℂ) (h : Points k → ℂ),
      Continuous f → HasCompactSupport f →
      tsupport f ⊆ {x | StrictMono (fun i => time (x i)) ∧ ∀ i, time (x i) < 0} →
      Continuous h → HasCompactSupport h →
      tsupport h ⊆ {y | StrictMono (fun i => time (y i)) ∧ ∀ i, 0 < time (y i)} →
      ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r →
        ‖(∫ x : Points n, ∫ y : Points k,
            T.correlation (some T.selected) (Fin.append a b)
              (WithLp.toLp 2 (Fin.append x.ofLp
                (fun i => y.ofLp i + EuclideanSpace.single timeAxis r))) * f x * h y) -
          (∫ x : Points n, T.correlation (some T.selected) a x * f x) *
          (∫ y : Points k, T.correlation (some T.selected) b y * h y)‖ ≤
          K * Real.exp (-m * r)) →
    ∀ ψ : T.H.carrier, (T.theory.energyMomentum.diagonal ψ).map time (Ioo 0 m) = 0

/-- The reduction: `H1` and `H2` together imply the official Yang–Mills existence-and-mass-gap
statement (`main` of the statement module). -/
theorem main : H1 → H2 → type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  intro h1 h2 g hg
  obtain ⟨C, hC, order, ho, T, hP, hCur, hS, ⟨f, hf⟩, m, hm, hcl⟩ := h1 g hg
  have hgap := h2 g C order T hP m hm hcl
  obtain ⟨c, hc, hne⟩ := positive_energy_of_centered T.theory hP.reconstruction.wightman.w0
    hP.reconstruction.wightman.w1.domain.normalizedVacuum _ (hP.nonfree.centered f) hf
  exact ⟨C, hC, order, ho, T, hP, hCur, hS, m, c, hm, hc,
    projection_eq_zero_of_diagonal _ m hgap, projection_ne_zero_of_diagonal _ c _ hne⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R2
