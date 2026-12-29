module

public import QINilpotent.PaperII.SymbolComplexTwist.Mark
public import QINilpotent.PaperII.SymbolComplexOrder.Homology

/-! The higher-degree loss condition is constant along each adjusted orbit. -/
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
variable {η : Axes (fullGroup H.horizontal) T U → ℝ} {a : Adjusts d F}
namespace Adjusts.Preserves
variable (m : a.Preserves) (x : Absolute H) (h : d.K.Highest η ρ)
include m x h

theorem twist_label (q : ℕ) (β : Axes (fullGroup H.horizontal) T U → ℝ) :
    a.twist (label q η β) = label q η (a.twist β) := by
  rw [label,map_sub,map_nsmul,m.fixes x h,label]

theorem occurs (v : d.K.Occurs η n q β) : d.K.Occurs η n q (a.twist β) := by
  obtain ⟨M,ng,ip,fd,⟨R⟩⟩ := cohomology d.chamber.polar n q
  obtain ⟨P⟩ := projection d.chamber.polar (kernel_stable H n)
  obtain ⟨z,u,p⟩ := (weight_iff R P).mp v
  have t := a.eigen_m p
  rw [m.twist_label x h] at t
  exact (weight_iff R P).mpr ⟨_,fun w =>
    u (act_inj R.ρ a.admissible (w.trans (map_zero _).symm)),t⟩

theorem higher (v : d.K.NoHigher η n q β) : d.K.NoHigher η n q (a.twist β) := by
  intro j u κ t s
  have l := m.adj.cone t
  rw [map_sub,a.cancel_twist] at l
  exact v u l (m.adj.occurs x h s)

end Adjusts.Preserves

end SymbolComplex

end QINilpotent.PaperII
