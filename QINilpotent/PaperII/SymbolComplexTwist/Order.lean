module

public import QINilpotent.PaperII.SymbolComplexRotation.Orientation

/-! The induced permutation preserves the positive cone and the simple roots. -/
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

namespace Adjusts.Preserves
variable {a : Adjusts d F} (m : a.Preserves)
include m

theorem roots (v : β ∈ d.K.positiveRoots) : a.twist β ∈ d.K.positiveRoots := by
  obtain ⟨p,X,n,k⟩ := v
  have t := a.root k
  rw [map_neg] at t
  refine ⟨?_,_,a.nonzero n,t⟩
  have b := m.negative k n (show (-β) d.K.dir < 0 from neg_lt_zero.mpr p)
  rwa [map_neg,Pi.neg_apply,neg_lt_zero] at b

theorem cone (v : β ∈ d.K.cone) : a.twist β ∈ d.K.cone := by
  induction v using AddSubmonoid.closure_induction with
  | mem γ p => exact AddSubmonoid.subset_closure (m.roots p)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h t => rw [map_add]; exact add_mem h t

theorem simple (v : d.K.Simple β) : d.K.Simple (a.twist β) := by
  refine ⟨m.roots v.1,fun γ g κ k t => ?_⟩
  exact v.2 _ (m.adj.roots g) _ (m.adj.roots k) (by rw [← map_add,← t,a.cancel_twist])

end Adjusts.Preserves

end SymbolComplex

end QINilpotent.PaperII
