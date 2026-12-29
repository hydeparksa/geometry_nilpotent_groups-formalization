module

public import QINilpotent.PaperII.SymbolComplexRotation.Compact

/-! The first variation in the skew centraliser. -/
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
variable {F A' Z W : V →L[ℝ] V}

theorem rot_derived (h : ClosedGroup G₀) (a : A' ∈ operators (MatrixGroup.K G₀)) :
    Keeps (derived (alg G₀)) A' := by
  have v : derived (alg G₀) ≤ (derived (alg G₀)).comap (rot A') := by
    refine derived_le (fun X x Z z => ?_)
    rw [Submodule.mem_comap,rot_br a]
    exact mem_derived (rot_alg h a x) (rot_alg h a z)
  exact fun _ u => v u

structure CompactElement (G₀ : Subgroup (V ≃ₗ[ℝ] V)) (T : Submodule ℝ (V →L[ℝ] V))
    (X : V →L[ℝ] V) : Prop where
  mem : X ∈ derived (alg G₀)
  skew : X† = -X
  cent : ∀ D ∈ T, br X D = 0

theorem CompactTorus.element (s : CompactTorus G₀ T U) (x : X ∈ U) :
    CompactElement G₀ T X :=
  ⟨s.le x,s.skew x,fun _ y => s.split x y⟩

namespace CompactElement

theorem rotate (u : CompactElement G₀ T X) (h : ClosedGroup G₀) (n : Normalises G₀ T F) :
    CompactElement G₀ T (rot F X) := by
  refine ⟨rot_derived h n.orthogonal u.mem,by rw [rot_adj,u.skew,map_neg],?_⟩
  intro D y
  rw [← cancel_rot n.orthogonal D,← rot_br n.orthogonal,u.cent _ (n.adjoint.keeps y),map_zero]

theorem stationary (u : CompactElement G₀ T Z) (v : CompactElement G₀ T W)
    (h : ClosedGroup G₀) (m : MaxSkew G₀ T Z W) : br Z W = 0 := by
  have r := (closed_alg h).ideal.le
  have e := first_variation (m (br Z W) (h.bracket (r u.mem) (r v.mem))
    (by rw [br_adj,u.skew,v.skew,map_neg br,LinearMap.neg_apply,map_neg,neg_neg,br_skew W])
    (fun D y => by
      have q := br_jacobi Z W D
      rwa [v.cent _ y,u.cent _ y,map_zero,map_zero,add_zero,eq_comm] at q))
  rw [br_skew (br Z W),map_neg,frob_symm,frob_br,v.skew,map_neg br,LinearMap.neg_apply,
    br_skew W Z,neg_neg,neg_eq_zero] at e
  exact frob_zero e

end CompactElement

end SymbolComplex

end QINilpotent.PaperII
