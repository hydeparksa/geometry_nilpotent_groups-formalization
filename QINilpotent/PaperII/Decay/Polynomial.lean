module

public import QINilpotent.PaperII.Automorphisms.Caccioppoli

/-! For small-energy decay only the first coordinate of the
linearised contact field is needed. Its first three layers give
the contact system of red:minimal directly on the test dual. -/
@[expose] public section
namespace QINilpotent.PaperII.Decay
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Cartan Variation
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    {Ω : Set G} {k : Test e Ω →ₗ[ℝ] L}
    [FiniteDimensional ℝ V]

open FiniteType

noncomputable def scalar {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : Test e Ω →ₗ[ℝ] E) : Dual ℝ E →ₗ[ℝ] Functional e Ω where
  toFun l := Complex.ofRealLI.toLinearMap.comp (l.comp u)
  map_add' := by
    intro l m
    ext ζ
    simp
  map_smul' := by
    intro a l
    ext ζ
    simp [Complex.real_smul]

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem scalar_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : Test e Ω →ₗ[ℝ] E) (l : Dual ℝ E) (ζ : Test e Ω) :
    scalar u l ζ = (l (u ζ) : ℂ) := rfl

noncomputable def truncation (k : Test e Ω →ₗ[ℝ] L) : Components V L (Functional e Ω) where
  u := scalar (H.first.comp k)
  w := {
    toFun a := scalar ((e.ad (i a)).toLinearMap.comp ((H.layer 1).comp k))
    map_add' := by
      intro a b
      apply LinearMap.ext
      intro l
      apply LinearMap.ext
      intro ζ
      simp only [LinearMap.add_apply,scalar_apply,LinearMap.comp_apply,map_add,
        ContinuousLinearMap.coe_coe,add_apply,Complex.ofReal_add]
    map_smul' := by
      intro r a
      apply LinearMap.ext
      intro l
      apply LinearMap.ext
      intro ζ
      simp only [LinearMap.smul_apply,scalar_apply,LinearMap.comp_apply,map_smul,
        ContinuousLinearMap.coe_coe,smul_apply,RingHom.id_apply,Complex.real_smul,smul_eq_mul,
        Complex.ofReal_mul] }
  z := scalar ((H.layer 2).comp k)

omit [FiniteDimensional ℝ V] in
theorem contact_component (hk : Contact H k) (v : V) (ζ : Test e Ω) (j : ℕ) :
    H.layer (j+1) (k (testField H.smooth Ω (i v) ζ)) =
      e.ad (i v) (H.layer j (k ζ)) := by
  have z := H.layer_zero (by omega : 0 ≠ j+1) (hk ζ v)
  rw [differential_apply,map_add,map_neg,neg_add_eq_zero] at z
  exact z.trans (by simpa only [zero_add] using
    component_bracket H (q := j) (mem_first_stratum e i v) (k ζ))

omit [FiniteDimensional ℝ V] in
theorem contact_solution (hk : Contact H k) :
    (truncation H k).solves H.tensor (horizontal (stratifiedLaw H) Ω i) := by
  constructor
  · intro a v l
    apply LinearMap.ext
    intro ζ
    change -(l (e.ad (i a) (H.layer 1 (k (testField H.smooth Ω (i v) ζ)))) : ℂ) +
      (l (H.tensor.T a v (H.first (k ζ))) : ℂ) = 0
    rw [contact_component H hk v ζ 0,H.tensor_eval,H.incl_first,neg_add_cancel]
  · intro a l
    apply LinearMap.ext
    intro ζ
    change -(l (H.layer 2 (k (testField H.smooth Ω (i a) ζ))) : ℂ) +
      (l (e.ad (i a) (H.layer 1 (k ζ))) : ℂ) = 0
    rw [contact_component H hk a ζ 1,neg_add_cancel]

theorem contact_polynomial [MeasurableSpace L] [BorelSpace L] (ν : Measure L)
    [IsAddHaarMeasure ν] (ho : IsOpen Ω) (hc : IsConnected Ω) (hs : H.tensor.first = ⊥) :
    ∃ n : ℕ, ∀ k : Test e Ω →ₗ[ℝ] L, Contact H k → ∀ l : Dual ℝ V,
      ∃ p, Poly n p ∧ Represents ν (scalar (H.first.comp k) l) p := by
  obtain ⟨n,b⟩ := FiniteType.contact_bound (M := Functional e Ω) (noCharacters_of_first hs) c
  exact ⟨n,fun k h l => polynomial_horizontal H ν ho hc
    (b _ (central_horizontal (stratifiedLaw H) H.triangular Ω i) _
      (contact_solution H h) l)⟩

end QINilpotent.PaperII.Decay
