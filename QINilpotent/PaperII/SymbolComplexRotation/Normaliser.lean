module

public import QINilpotent.PaperII.SymbolComplexRotation.Stationary

/-! The compact part of a regular direction is regular in the skew centraliser. -/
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

namespace Aligned

variable (d : Aligned H Y U)

noncomputable abbrev pole : V →L[ℝ] V := d.K.dir.2.val

theorem pole_mem : d.pole ∈ U := d.K.dir.2.property

theorem skew_of_commute (v : CompactElement (fullGroup H.horizontal) T X)
    (u : br d.pole X = 0) : X ∈ U := by
  apply d.compact.maximal v.mem v.skew v.cent
  intro W w
  have t : comm V (d.K.axis d.K.dir) (inc X) = 0 := by
    have r : br d.K.dir.1.val X = 0 := by
      rw [br_skew,v.cent _ d.K.dir.1.property.1,neg_zero]
    rw [d.axis,axis_apply,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,comm_inc,
      comm_inc,r,show br d.K.dir.2.val X = 0 from u,map_zero,smul_zero,add_zero]
  have z := d.centralise (mem_inc.mpr v.mem) t (0,⟨W,w⟩)
  rw [d.axis,axis_compact,map_smul,LinearMap.smul_apply,comm_inc] at z
  rw [br_skew,inc_injective (((smul_eq_zero.mp z).resolve_left Complex.I_ne_zero).trans
    (map_zero inc).symm),neg_zero]

theorem keeps (n : Normalises (fullGroup H.horizontal) T F)
    (m : MaxSkew (fullGroup H.horizontal) T d.pole (rot F d.pole)) : Keeps U F := by
  have x := d.compact.element d.pole_mem
  have y := x.rotate d.chamber.closed n
  have z := d.skew_of_commute y (x.stationary y d.chamber.closed m)
  have w : Keeps U (F†) := by
    intro W v
    apply d.skew_of_commute ((d.compact.element v).rotate d.chamber.closed n.adjoint)
    apply rot_injective n.orthogonal
    rw [rot_br n.orthogonal,cancel_rot n.orthogonal,d.compact.comm z v,map_zero]
  simpa only [ContinuousLinearMap.adjoint_adjoint] using w.adjoint n.adjoint.orthogonal

end Aligned

structure Adjusts (d : Aligned H Y U) (F : V →L[ℝ] V) : Prop where
  member : F ∈ operators (Mstar (fullGroup H.horizontal) Y)
  kept : Keeps U F

theorem Aligned.factors (d : Aligned H Y U) (a : A' ∈ operators (fullGroup H.horizontal)) :
    ∃ B ∈ MatrixGroup.principal (fullGroup H.horizontal), ∃ F, Adjusts d F ∧ A' = B * F ∧
      MaxSkew (fullGroup H.horizontal) T d.pole (rot F d.pole) := by
  obtain ⟨B,h,F,v,e,m⟩ := skew_factors d.chamber a d.pole
  exact ⟨B,h,F,⟨v,d.keeps (mem_Mstar.mp v).1 m⟩,e,m⟩

namespace Adjusts
variable (a : Adjusts d F)

include a

theorem normalises : Normalises (fullGroup H.horizontal) T F :=
  (mem_Mstar.mp a.member).1

theorem orthogonal : F ∈ operators (MatrixGroup.K (fullGroup H.horizontal)) :=
  a.normalises.orthogonal

theorem admissible : F ∈ operators (fullGroup H.horizontal) :=
  (mem_K.mp a.orthogonal).1

theorem adj : Adjusts d (F†) := ⟨adj_Mstar a.member,a.kept.adjoint a.orthogonal⟩

theorem onSlice : Normalises (fullGroup H.horizontal) (slice (fullGroup H.horizontal) T) F :=
  ⟨a.orthogonal,fun _ v => ⟨a.normalises.keeps v.1,rot_derived d.chamber.closed a.orthogonal v.2⟩⟩

theorem onCompact : Normalises (fullGroup H.horizontal) U F := ⟨a.orthogonal,a.kept⟩

end Adjusts

end SymbolComplex

end QINilpotent.PaperII
