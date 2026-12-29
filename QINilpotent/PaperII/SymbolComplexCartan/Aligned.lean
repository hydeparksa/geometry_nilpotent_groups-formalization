module

public import QINilpotent.PaperII.SymbolComplexCartan.Neutral

/-! Absolute positive roots are chosen compatibly with the restricted positive roots. -/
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
variable {Γ : ChamberC H (Axes (fullGroup H.horizontal) T U)}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}

structure Aligned (H : Stratified e D i c) (Y : T) (U : Submodule ℝ (V →L[ℝ] V)) where
  chamber : Chamber (fullGroup H.horizontal) Y
  compact : CompactTorus (fullGroup H.horizontal) T U
  K : ChamberC H (Axes (fullGroup H.horizontal) T U)
  axis : K.axis = axisMap (fullGroup H.horizontal) T U
  split : slice (fullGroup H.horizontal) T
  central : Y.val - split.val ∈ centre (alg (fullGroup H.horizontal))
  prior : ∀ β X, K.At β X → X ≠ 0 →
    (0 < β (split,0) → 0 < β K.dir) ∧ (β (split,0) < 0 → β K.dir < 0)
  detect : ∀ β X, K.At β X → X ≠ 0 → β K.dir = 0 → β = 0

theorem aligned_at (c₀ : Chamber (fullGroup H.horizontal) Y)
    (s : CompactTorus (fullGroup H.horizontal) T U) :
    Nonempty (Aligned H Y U) := by
  have y := (c₀.torus.split c₀.closed c₀.polar).ge Y.property
  obtain ⟨A,a,B,b,r⟩ := Submodule.mem_sup.mp y
  let W : slice (fullGroup H.horizontal) T := ⟨B,b⟩
  obtain ⟨f⟩ := (axis_diagonal H c₀.torus s).frame
  obtain ⟨Z,h⟩ := axis_direction H f (W,0)
  let K : ChamberC H (Axes (fullGroup H.horizontal) T U) :=
    ⟨axisMap _ _ _,axis_mem s,axis_diagonal H c₀.torus s,Z,
      axis_neutral H c₀ s f Z (fun j k => (h j k).1)⟩
  refine ⟨c₀,s,K,rfl,W,?_,?_,?_⟩
  · rw [← r,show W.val = B from rfl,add_sub_cancel_right]
    exact a.1
  · intro β X t n
    obtain ⟨j,k,rfl⟩ := t.horizontal_difference f n
    simp only [Pi.sub_apply,sub_pos,sub_neg]
    exact ⟨(h j k).2,(h k j).2⟩
  intro β X t n o
  obtain ⟨j,k,rfl⟩ := t.horizontal_difference f n
  exact sub_eq_zero.mpr ((h j k).1 (sub_eq_zero.mp o))

theorem aligned (c₀ : Chamber (fullGroup H.horizontal) Y) :
    ∃ U, Nonempty (Aligned H Y U) := by
  obtain ⟨U,s⟩ := compact_torus_exists (fullGroup H.horizontal) T
  exact ⟨U,aligned_at c₀ s⟩

namespace Aligned
variable (d : Aligned H Y U)

theorem hermitian : d.K.Hermitian := by
  intro x
  rw [d.axis,axis_hermitian d.chamber.torus d.compact]

theorem commute (x y) : comm V (d.K.axis x) (d.K.axis y) = 0 := by
  rw [d.axis,axis_commute d.chamber.torus d.compact]

theorem centralise (v : X' ∈ semisimpleC (fullGroup H.horizontal))
    (h : comm V (d.K.axis d.K.dir) X' = 0) (t) :
    comm V (d.K.axis t) X' = 0 := by
  have z := d.K.neutral X' v h
  clear h v
  induction z using Submodule.span_induction with
  | mem _ u => obtain ⟨i,rfl⟩ := u; exact d.commute _ _
  | zero => rw [map_zero]
  | add _ _ _ _ a b => rw [map_add,a,b,add_zero]
  | smul _ _ _ a => rw [map_smul,a,smul_zero]

end Aligned

end SymbolComplex

end QINilpotent.PaperII
