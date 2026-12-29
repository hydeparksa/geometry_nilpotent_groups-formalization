module

public import QINilpotent.PaperII.SymbolComplexTop.Maximal

/-! A highest horizontal point remains characteristic after projecting its terminal component. -/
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
    {H : Stratified e D i c} {n j r q : ℕ}
    {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
variable {w : Dual ℂ (Vec (Chain L n))} {U : Chain L n →ₗ[ℝ] Bundle H}
    (f : Spectrum K.hor) (g : Spectrum (K.ch n))

variable (h : K.Highest μ ρ) (a : Absolute H) (u : Eig K.hor μ v') (e₀ : ρ v' = 1)
    (t : CharH H U ξ w) (b : ξ v' ≠ 0) (m : Bound g U v' θ)
    {z : Dual ℂ (Vec (Chain L n))} (s : RowEig (K.ch n) θ z)
    (k : ∀ j, g.wt j = θ → z (g.basis j) = w (g.basis j))

include h a u e₀ t b m s k in
theorem sample_eq (p : Words (Ix V) (Ix (Chain L n)) r) (y : cost f g p = r • μ + θ) :
    sample f.basis g.basis r (ξ v' • ρ) z p = sample f.basis g.basis r ξ w p := by
  unfold sample
  by_cases q : w (g.basis p.2) = 0
  · have l : z (g.basis p.2) = 0 := by
      by_contra v
      exact v ((k _ ((g.eig _).pair s v)).trans q)
    rw [q,l,mul_zero,mul_zero]
  have d := m p.2 ⟨_,_,t,b,q⟩
  have v := dominant_sum f h a p.1.val
  unfold cost at y
  have cy := congrFun y K.dir
  rw [Pi.add_apply,Pi.add_apply,Pi.smul_apply] at cy
  rw [p.1.property] at v
  obtain ⟨l,r₀⟩ := tight_sum f h a u e₀ ξ p.1.val (by rw [p.1.property]; linarith)
  rw [l,p.1.property] at y
  rw [k _ (add_left_cancel y),r₀]

include f h a u e₀ t b m s k in
theorem project_char (c : Covariant H U) : CharH H U ρ z := by
  have v : RowEig K.hor μ (ξ v' • ρ) := by
    intro i x
    rw [LinearMap.smul_apply,LinearMap.smul_apply,h.wt i,smul_eq_mul,smul_eq_mul,mul_left_comm]
  have y : CharH H U (ξ v' • ρ) z := by
    apply char_of_table f.basis g.basis
    intro r
    obtain ⟨d,l,j,i⟩ := table_project f g c t r (r • μ + θ)
    have p : sample f.basis g.basis r (ξ v' • ρ) z = d := by
      funext a'
      by_cases q : cost f g a' = r • μ + θ
      · exact (sample_eq f g h a u e₀ t b m s k _ q).trans (j a' q).symm
      rw [i _ q]
      by_contra l
      exact q (top_sample f g v s _ l)
    rw [p]
    exact l
  have r := CharC.scale y (ξ v')⁻¹ 1
  rwa [inv_smul_smul₀ b,one_smul] at r

end SymbolComplex

end QINilpotent.PaperII
