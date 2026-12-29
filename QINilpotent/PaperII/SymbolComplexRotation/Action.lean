module

public import QINilpotent.PaperII.SymbolComplexRotation.Normaliser

/-! An adjusted representative acts by a real linear transformation on the absolute Cartan. -/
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
namespace Adjusts
variable (a : Adjusts d F)

noncomputable def act : Axes (fullGroup H.horizontal) T U ≃ₗ[ℝ] Axes (fullGroup H.horizontal) T U :=
  a.onSlice.onT.prodCongr a.onCompact.onT

noncomputable def twist : End ℝ (Axes (fullGroup H.horizontal) T U → ℝ) where
  toFun β := β ∘ a.act.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem twist_apply (β) (x) : a.twist β x = β (a.act.symm x) := rfl

theorem cancel_twist (β) : a.adj.twist (a.twist β) = β := by
  funext t
  rw [twist_apply,twist_apply]
  have z : a.adj.act.symm t = a.act t := by
    apply Prod.ext
    · apply Subtype.ext
      change rot ((F†)†) _ = rot F _
      rw [ContinuousLinearMap.adjoint_adjoint]
    apply Subtype.ext
    change rot ((F†)†) _ = rot F _
    rw [ContinuousLinearMap.adjoint_adjoint]
  rw [z,a.act.symm_apply_apply]

theorem twist_cancel (β) : a.twist (a.adj.twist β) = β := by
  funext t
  rw [twist_apply,twist_apply]
  exact congrArg β (a.adj.act.symm_apply_apply t)

theorem axis (t) : d.K.axis (a.act t) = base (rot F) (d.K.axis t) := by
  rw [d.axis,axis_apply,axis_apply,map_add,map_smul,base_inc,base_inc]
  rfl

theorem axis_symm (t) : d.K.axis (a.act.symm t) = base (rot (F†)) (d.K.axis t) :=
  a.adj.axis t

include a

theorem cancel (X : Vec (V →L[ℝ] V)) : base (rot (F†)) (base (rot F) X) = X := by
  apply coordinates
  · rw [re_base,re_base,rot_cancel a.orthogonal]
  rw [im_base,im_base,rot_cancel a.orthogonal]

theorem inverse (X : Vec (V →L[ℝ] V)) : base (rot F) (base (rot (F†)) X) = X := by
  apply coordinates
  · rw [re_base,re_base,cancel_rot a.orthogonal]
  rw [im_base,im_base,cancel_rot a.orthogonal]

theorem nonzero (n : X' ≠ 0) : base (rot F) X' ≠ 0 :=
  fun z => n (by rw [← a.cancel X',z,map_zero])

theorem bracket (X Y : Vec (V →L[ℝ] V)) :
    base (rot F) (comm V X Y) = comm V (base (rot F) X) (base (rot F) Y) := by
  induction X using vec_induction with
  | add v w p q => rw [map_add,LinearMap.add_apply,map_add,p,q,map_add,map_add,LinearMap.add_apply]
  | mul t v p => rw [map_smul,LinearMap.smul_apply,map_smul,p,map_smul,map_smul,LinearMap.smul_apply]
  | real v =>
    induction Y using vec_induction with
    | real w => rw [comm_inc,base_inc,base_inc,base_inc,comm_inc,rot_br a.orthogonal]
    | add z w p q => rw [map_add,map_add,p,q,map_add,map_add]
    | mul t w p => rw [map_smul,map_smul,p,map_smul,map_smul]

theorem root (u : d.K.At β X') : d.K.At (a.twist β) (base (rot F) X') := by
  refine ⟨mem_map (rot_derived d.chamber.closed a.orthogonal) u.1,?_⟩
  intro t
  have v := congrArg (base (rot F)) (u.2 (a.act.symm t))
  unfold ChamberC.adj at v ⊢
  rwa [a.axis_symm,a.bracket,a.inverse,map_smul] at v

end Adjusts

end SymbolComplex

end QINilpotent.PaperII
