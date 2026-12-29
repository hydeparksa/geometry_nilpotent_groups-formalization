module

public import QINilpotent.PaperII.SymbolComplexTest.Criteria
public import QINilpotent.PaperII.SymbolComplexRigidity.Polar

/-! A real homogeneous frame for the analytic construction. The Cartan splitting is used only after complexification. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {x y : L} {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}

theorem real_frame (H : Stratified e D i c) : Nonempty (SymbolTest.Frame H
    (0 : (⊥ : Submodule ℝ (V →L[ℝ] V))) 0) := by
  classical
  let T : Submodule ℝ (V →L[ℝ] V) := ⊥
  let S := letters H (0 : T) 0
  have st : Submodule.span ℝ S = ⊤ := by
    apply top_unique
    rw [← H.total]
    refine iSup_le fun j x h => Submodule.subset_span ⟨j,0,⟨h,?_⟩,(cone H (0 : T)).zero_mem⟩
    intro Z
    have e : Z.val = 0 := Z.property
    have l : flow (0 : V →L[ℝ] V) 1 = 1 := by rw [flow,smul_zero,NormedSpace.exp_zero]
    rw [toral,normal,e,l,LinearMap.zero_apply,neg_zero,Real.exp_zero,one_smul,extend_one,one_smul]
    rfl
  obtain ⟨U,hu,eq,hi⟩ := exists_linearIndependent ℝ S
  have he : ⊤ ≤ Submodule.span ℝ (range (Subtype.val : U → L)) := by
    simpa using (eq.trans st).ge
  let b := Basis.mk hi he
  let : Finite U := hi.finite
  let : Fintype U := Fintype.ofFinite _
  let f := Fintype.equivOfCardEq ((finrank_eq_card_basis b).symm.trans (Fintype.card_fin _).symm)
  have a k : (b.reindex f) k ∈ letters H (0 : T) 0 := by
    rw [Basis.reindex_apply,Basis.mk_apply]
    exact hu (f.symm k).property
  choose j δ h using a
  exact ⟨b.reindex f,j,δ,fun k => (h k).1,fun k => (h k).2⟩

theorem Absolute.irreducible (a : Absolute H) : Adapted.Irreducible (fullGroup H.horizontal) := by
  intro E t
  by_cases b : E = ⊥
  · exact Or.inl b
  obtain ⟨v,hv,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot b
  have w : inc v ≠ 0 := by
    intro l
    exact n (inc_injective (l.trans (map_zero inc).symm))
  have p : E.baseChange ℂ = ⊤ := by
    apply top_unique
    rw [← operator_span a w]
    apply Submodule.span_le.mpr
    rintro z ⟨_,⟨k,m,rfl⟩,rfl⟩
    rw [base_inc]
    apply mem_inc.mpr
    rw [← t k m]
    exact ⟨_,hv,rfl⟩
  right
  apply top_unique
  intro v _
  rw [← mem_inc,p]
  exact Submodule.mem_top

end SymbolComplex

end QINilpotent.PaperII
