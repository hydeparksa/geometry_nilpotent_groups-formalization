module

public import QINilpotent.PaperII.SymbolComplexRotation.Action

/-! Restriction of absolute roots to the split torus, including the zero restriction. -/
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
    {A : L →L[ℝ] L} {X B P : V →L[ℝ] V}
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
variable {Γ : ChamberC H (Axes (fullGroup H.horizontal) T U)}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}
variable {F A' Z W : V →L[ℝ] V}
variable {d : Aligned H Y U}

def SplitAt (χ : T →ₗ[ℝ] ℝ) (X : Vec (V →L[ℝ] V)) :=
  ∀ Z : T, comm V (inc Z.val) X = (χ Z : ℂ) • X

theorem SplitAt.parts (a : SplitAt χ X') (v : X' ∈ algebraC G₀) :
    re X' ∈ rootSpace G₀ T χ ∧ im X' ∈ rootSpace G₀ T χ := by
  obtain ⟨p,q⟩ := mem_base.mp v
  refine ⟨⟨p,fun Z => ?_⟩,q,fun Z => ?_⟩
  · have m := a Z
    rw [comm,base₂_inc,← cast_smul] at m
    rw [← re_base,m,map_smul]
  have m := a Z
  rw [comm,base₂_inc,← cast_smul] at m
  rw [← im_base,m,map_smul]

theorem SplitAt.occurs (a : SplitAt χ X') (v : X' ∈ algebraC G₀) (n : X' ≠ 0) :
    χ ∈ adjointWeights G₀ T := by
  obtain ⟨p,q⟩ := a.parts v
  apply mem_adjointWeights.mpr
  by_cases z : re X' = 0
  · exact ⟨_,q,fun h => n (by rw [← expansion X',z,h,map_zero,smul_zero,add_zero])⟩
  exact ⟨_,p,z⟩

namespace Aligned

variable (d : Aligned H Y U)

include d in
theorem central_comm (v : X' ∈ semisimpleC (fullGroup H.horizontal))
    (p : Z ∈ centre (alg (fullGroup H.horizontal))) : comm V (inc Z) X' = 0 := by
  have t := ((mem_centre (closed_alg d.chamber.closed)
    (stable_alg d.chamber.closed d.chamber.polar)).mp p).2
  obtain ⟨h,k⟩ := mem_base.mp (mem_algebra d.chamber.closed v)
  rw [comm,base₂_inc,base_ker]
  exact ⟨t _ h,t _ k⟩

theorem restrict_root (v : d.K.At β X') (n : X' ≠ 0) : ∃ χ : T →ₗ[ℝ] ℝ, SplitAt χ X' := by
  have t (Z : T) : ∃ r : ℝ, comm V (inc Z.val) X' = (r : ℂ) • X' := by
    have u := (d.chamber.torus.split d.chamber.closed d.chamber.polar).ge Z.property
    obtain ⟨W,w,P,p,e⟩ := Submodule.mem_sup.mp u
    let x : Axes (fullGroup H.horizontal) T U := (⟨P,p⟩,0)
    refine ⟨β x,?_⟩
    rw [← e,map_add,map_add,LinearMap.add_apply,d.central_comm v.1 w.1,zero_add]
    have q := v.2 x
    unfold ChamberC.adj at q
    rwa [d.axis,axis_split] at q
  choose r u using t
  obtain ⟨χ,e⟩ := weight_linear (((comm V).restrictScalars ℝ).comp
    (inc.comp T.subtype)) (γ := r) u n
  exact ⟨χ,by unfold SplitAt;rw [e];exact u⟩

theorem split_value (v : d.K.At β X') (n : X' ≠ 0) (p : SplitAt χ X') :
    β (d.split,0) = χ Y := by
  have c := d.central_comm v.1 d.central
  rw [map_sub,map_sub,LinearMap.sub_apply,sub_eq_zero,p Y] at c
  have m := v.2 (d.split,0)
  rw [ChamberC.adj,d.axis,axis_split,← c] at m
  exact Complex.ofReal_injective (smul_left_injective ℂ n m.symm)

end Aligned

theorem Adjusts.restrict_root (a : Adjusts d F) (p : SplitAt χ X') :
    SplitAt (a.normalises.twist χ) (base (rot F) X') := by
  intro Z
  obtain ⟨W,rfl⟩ := a.normalises.onT.surjective Z
  rw [Normalises.onT_eq,← base_inc,← a.bracket,p W,map_smul,Normalises.twist_onT]

end SymbolComplex

end QINilpotent.PaperII
