module

public import QINilpotent.PaperII.SymbolComplexRelation.Root
public import QINilpotent.PaperII.SymbolComplexDominance.Ascent
public import QINilpotent.PaperII.SymbolComplexDominance.Nontrivial

/-! Non-trivial highest second homology weights and the order used to compare their losses. -/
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
    {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {A : L →L[ℝ] L} {X B P : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type uv} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H 1 q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {χ ψ : T →ₗ[ℝ] ℝ}
variable {Γ : ChamberC H (Axes (fullGroup H.horizontal) T U)}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}
variable {F A' Z W : V →L[ℝ] V}
variable {d : Aligned H Y U}
variable {η : Axes (fullGroup H.horizontal) T U → ℝ} {a : Adjusts d F}
variable {u₁ v₁ : Vec M} {l : Dual ℂ (Vec M)}
open Stratified

namespace ChamberC

/-- A nonzero highest weight in homogeneous second homology.
The paired statement in cohomology uses the transported positive system. -/
def HighWeight (K : ChamberC H ι) (q : ℕ) (θ : ι → ℝ) :=
  θ ≠ 0 ∧ ∃ (M : Type uv) (_ : NormedAddCommGroup M) (_ : InnerProductSpace ℝ M)
    (_ : FiniteDimensional ℝ M) (R : Cohomology H 1 q M), ∃ x ≠ 0, K.Summit R θ x

theorem HighWeight.of_summit (s : K.Summit R θ u₁) (u : u₁ ≠ 0) (v : θ ≠ 0) :
    K.HighWeight q θ := ⟨v,M,inferInstance,inferInstance,inferInstance,R,u₁,u,s⟩

theorem HighWeight.of_row (p : PolarGroup (fullGroup H.horizontal)) (her : K.Hermitian)
    (s : K.High R θ l) (v : θ ≠ 0) : K.HighWeight q θ := by
  obtain ⟨x,rfl⟩ := (euclid M).h_onto l
  exact .of_summit (s.summit p her) (fun u => s.ne (by rw [u,RealPair.h_zero])) v

theorem HighWeight.row (p : PolarGroup (fullGroup H.horizontal)) (her : K.Hermitian)
    (v : K.HighWeight q θ) :
    θ ≠ 0 ∧ ∃ (M : Type uv) (_ : NormedAddCommGroup M) (_ : InnerProductSpace ℝ M)
      (_ : FiniteDimensional ℝ M) (R : Cohomology H 1 q M) (l : Dual ℂ (Vec M)), K.High R θ l := by
  obtain ⟨n,M,b,c,h,R,x,u,t⟩ := v
  exact ⟨n,M,b,c,h,R,_,t.dual p her u⟩

theorem HighWeight.occurs (p : PolarGroup (fullGroup H.horizontal)) (v : K.HighWeight q θ)
    (μ : ι → ℝ) : K.Occurs μ 1 q (q • μ - θ) := by
  obtain ⟨_,M,b,c,h,R,x,u,t⟩ := v
  obtain ⟨P⟩ := projection p (kernel_stable H 1)
  apply (weight_iff R P).mpr
  rw [label,sub_sub_cancel]
  exact ⟨x,u,t.wt⟩

theorem HighWeight.bound (p : PolarGroup (fullGroup H.horizontal)) (v : K.HighWeight q θ) :
    q ≤ 2*(c+1) := by
  obtain ⟨B,h,_,t⟩ := v.occurs p 0
  exact degree_limit H h.deg (fun b => t (by rw [b];exact Submodule.zero_mem _))

theorem HighWeight.ascends (p : PolarGroup (fullGroup H.horizontal)) (her : K.Hermitian)
    (a : Absolute H) (h : K.Highest μ ρ) (r : K.HighWeight q θ)
    (t : ¬ K.NoHigher μ 1 q (q • μ - θ)) :
    ∃ j γ, q < j ∧ (q • μ - θ) - (j • μ - γ) ∈ K.cone ∧ K.HighWeight j γ := by
  unfold NoHigher at t
  push Not at t
  obtain ⟨j,l,κ,u,w⟩ := t
  obtain ⟨M,ng,ip,fd,⟨R⟩⟩ := cohomology p 1 j
  obtain ⟨P⟩ := projection p (kernel_stable H 1)
  obtain ⟨z,n,k⟩ := (weight_iff R P).mp w
  obtain ⟨γ,d,y,b,m⟩ := ascent p her k n
  have e : (q • μ - θ) - (j • μ - γ) ∈ K.cone := by
    rw [show (q • μ - θ) - (j • μ - γ) = ((q • μ - θ) - κ) + (γ-label j μ κ) by
      unfold label; abel]
    exact K.cone.add_mem u d
  obtain ⟨v,M₀,g,f,s,Q,x,t,r₀⟩ := r
  exact ⟨j,γ,l,e,.of_summit m b (r₀.higher p her a h t v l.le e)⟩

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
