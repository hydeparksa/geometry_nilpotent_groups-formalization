module

public import QINilpotent.PaperII.SymbolComplexRotation.Orientation

/-! Covariance of the infinitesimal action in the horizontal and homology modules. -/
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

omit [Module.Finite ℝ E] in
theorem base_inj {f : End ℝ E} (a : Function.Injective f) : Function.Injective (base f) := by
  intro x y e
  apply coordinates
  · exact a (by rw [← re_base,← re_base,e])
  exact a (by rw [← im_base,← im_base,e])

omit [Module.Finite ℝ E] in
theorem Diff.covariance (δ : Diff G₀ u₀)
    (a : ∀ X ∈ alg G₀, ∀ v, δ.d (rot F X) (u₀ F v) = u₀ F (δ.d X v))
    (p : X' ∈ algebraC G₀) (w : Vec E) :
    δ.dc (base (rot F) X') (base (u₀ F) w) = base (u₀ F) (δ.dc X' w) := by
  refine sub_induction (motive := fun X => δ.dc (base (rot F) X) (base (u₀ F) w) =
    base (u₀ F) (δ.dc X w)) p ?_ ?_ ?_
  · intro X r
    rw [base_inc,dc_inc,dc_inc]
    induction w using vec_induction with
    | real v => rw [base_inc,base_inc,base_inc,base_inc,a X r v]
    | add x y m n => rw [map_add,map_add,m,n,map_add,map_add]
    | mul t x m => rw [map_smul,map_smul,m,map_smul,map_smul]
  · intro X Y m n
    rw [map_add,map_add,LinearMap.add_apply,m,n,map_add,LinearMap.add_apply,map_add]
  intro t X m
  rw [map_smul,map_smul,LinearMap.smul_apply,m,map_smul,LinearMap.smul_apply,map_smul]

theorem act_inj (r : Rep G₀ M) (m : F ∈ operators G₀) : Function.Injective (base (actM r F)) :=
  base_inj (f := actM r F) (r.injective m)

theorem act_mul (r : Rep G₀ M) (a : F ∈ operators G₀) (b : B ∈ operators G₀) (u : Vec M) :
    base (actM r (F * B)) u = base (actM r F) (base (actM r B) u) := by
  rw [← LinearMap.comp_apply,← base_comp]
  unfold actM
  rw [r.mul a b]
  rfl

namespace Adjusts
variable (a : Adjusts d F)

include a

theorem inj : Function.Injective (base (actV F)) := by
  obtain ⟨b,_,e⟩ := a.admissible
  rw [← e]
  exact base_inj b.injective

theorem dv_rotate (p : X' ∈ algebraC (fullGroup H.horizontal)) (w : Vec V) :
    dv H (base (rot F) X') (base (actV F) w) = base (actV F) (dv H X' w) :=
  (diffV _).covariance (fun X _ v => rot_apply a.orthogonal X v) p w

theorem dm_rotate (R : Cohomology H n q M) (p : X' ∈ algebraC (fullGroup H.horizontal)) (w : Vec M) :
    dm R (base (rot F) X') (base (actM R.ρ F) w) = base (actM R.ρ F) (dm R X' w) :=
  (diffM _ _).covariance (fun _ x v => R.ρ.d_rotate d.chamber.closed a.orthogonal x v) p w

theorem eigen (m : Eig d.K.hor β u') : Eig d.K.hor (a.twist β) (base (actV F) u') := by
  intro t
  obtain ⟨x,rfl⟩ := a.act.surjective t
  rw [ChamberC.hor,a.axis,a.dv_rotate (d.K.in_alg x),← ChamberC.hor,m,map_smul,twist_apply,
    a.act.symm_apply_apply]

theorem eigen_m {z : Vec M} (m : Eig (d.K.modl R) β z) :
    Eig (d.K.modl R) (a.twist β) (base (actM R.ρ F) z) := by
  intro t
  obtain ⟨x,rfl⟩ := a.act.surjective t
  rw [ChamberC.modl,a.axis,a.dm_rotate R (d.K.in_alg x),← ChamberC.modl,m,map_smul,twist_apply,
    a.act.symm_apply_apply]

end Adjusts

end SymbolComplex

end QINilpotent.PaperII
