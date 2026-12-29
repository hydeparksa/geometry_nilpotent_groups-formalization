module

public import QINilpotent.PaperII.SymbolComplexMetric.Bracket
public import QINilpotent.PaperII.Roots.Components

/-! A maximal commuting skew family in the centraliser of a split torus. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {x y : L} {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {X B P : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {χ ψ : T →ₗ[ℝ] ℝ}

structure CompactFamily (G : Subgroup (V ≃ₗ[ℝ] V)) (T U : Submodule ℝ (V →L[ℝ] V)) : Prop where
  le : U ≤ derived (alg G)
  skew : ∀ ⦃X⦄, X ∈ U → X† = -X
  split : ∀ ⦃X Z⦄, X ∈ U → Z ∈ T → br X Z = 0
  comm : ∀ ⦃X Y⦄, X ∈ U → Y ∈ U → br X Y = 0

structure CompactTorus (G : Subgroup (V ≃ₗ[ℝ] V)) (T U : Submodule ℝ (V →L[ℝ] V)) : Prop
    extends CompactFamily G T U where
  maximal : ∀ ⦃X⦄, X ∈ derived (alg G) → X† = -X → (∀ A ∈ T, br X A = 0) →
    (∀ Y ∈ U, br X Y = 0) → X ∈ U

theorem CompactFamily.enlarge (h : CompactFamily G₀ T U) (x : X ∈ derived (alg G₀)) (s : X† = -X)
    (l : ∀ A ∈ T, br X A = 0) (c : ∀ Y ∈ U, br X Y = 0) : CompactFamily G₀ T (U ⊔ ℝ ∙ X) := by
  refine ⟨sup_le h.le (Submodule.span_le.mpr (singleton_subset_iff.mpr x)),?_,?_,?_⟩
  · intro A a
    obtain ⟨B,b,C,m,rfl⟩ := Submodule.mem_sup.mp a
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp m
    rw [map_add,h.skew b,adj_smul,s,smul_neg,neg_add]
  · intro A Y a y
    obtain ⟨B,b,C,m,rfl⟩ := Submodule.mem_sup.mp a
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp m
    rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,h.split b y,l _ y,smul_zero,
      add_zero]
  · intro A B a b
    obtain ⟨C,cC,E,e,rfl⟩ := Submodule.mem_sup.mp a
    obtain ⟨D,cD,F,f,rfl⟩ := Submodule.mem_sup.mp b
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp e
    obtain ⟨q,rfl⟩ := Submodule.mem_span_singleton.mp f
    have d : br C X = 0 := by rw [br_skew,c _ cC,neg_zero]
    have z : br X X = 0 := sub_self _
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,h.comm cC cD,d,
      c _ cD,z,smul_zero,add_zero]

theorem compact_torus_exists (G₀ : Subgroup (V ≃ₗ[ℝ] V)) (T : Submodule ℝ (V →L[ℝ] V)) :
    ∃ U, CompactTorus G₀ T U := by
  have b : CompactFamily G₀ T ⊥ := by
    refine ⟨bot_le,?_,?_,?_⟩
    · intro X h
      rw [Submodule.mem_bot] at h
      rw [h,map_zero,neg_zero]
    · intro X Y h _
      rw [Submodule.mem_bot] at h
      rw [h,map_zero];rfl
    · intro X Y h _
      rw [Submodule.mem_bot] at h
      rw [h,map_zero];rfl
  obtain ⟨U,t⟩ := exists_maximal_of_wellFoundedGT (CompactFamily G₀ T) ⟨⊥,b⟩
  refine ⟨U,t.prop,?_⟩
  intro X x s l c
  exact t.le_of_ge (t.prop.enlarge x s l c) le_sup_left
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))

end SymbolComplex

end QINilpotent.PaperII
