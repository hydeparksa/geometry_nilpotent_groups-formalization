module

public import QINilpotent.PaperI.HessianSlow.Squares

/-! Pure powers control the potential. The mixed order then isolates each row at height 1 − 3ε/2. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {Ω G L U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {S : Action G (Hilbert μ)} {R : Potential S T} {A B : Coefficients Ω U}
variable {f g h : G → Ω → ℝ} [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] {σ : DyadicLaw G} {a b d : ℝ}
variable [IsTopologicalGroup G] [SFinite ν] [ν.IsMulRightInvariant]
variable [IsProbabilityMeasure μ] [MeasurableSpace L] (ρ : Measure L)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} (H : Stratified e δ i c)
    [FiniteDimensional ℝ L] [BorelSpace L] [IsAddHaarMeasure ρ]
    (I : Letter e σ S X a) (J : Letter e σ S Y b)
variable {D E : Submodule ℝ U} {ε : ℝ} {y : U}
    [FiniteDimensional ℝ U] (s : Slow R σ D E ε) (hI : Equations R e X A)
    (hJ : Equations R e Y B)

namespace Slow

include H s

theorem third_high {ι : Type*} [Finite ι] (v : Basis ι ℝ V)
    (letters : ∀ j, ∃ A, Equations R e (i (v j)) A ∧
      (Nonempty (Letter e σ S (i (v j)) 1) ∧ A.i ∈ D ∨ Nonempty (Letter e σ S (i (v j)) (1-ε)))) :
    High (Square μ) ρ (observe ν σ e (3-5*ε/2) R.third) := by
  refine High.of_powers H (squareCosts μ) v fun j => ⟨2,?_⟩
  rw [pow_two,mul_apply_eq_comp]
  obtain ⟨A,h,hj⟩ := letters j
  rcases hj with ⟨I,hy⟩ | J
  · exact s.long_square ν ρ H h (Classical.choice I) hy
  exact s.short_square ν ρ H h (Classical.choice J)

include hI hJ in
theorem row_high (I₁ : Letter e σ S X 1) (J₀ : Letter e σ S Y (1-ε))
    (hy : A.i ∈ D) (hh : High (Square μ) ρ (observe ν σ e (3-5*ε/2) R.third)) :
    High (Square μ) ρ (observe ν σ e (1-3*ε/2) (R.first.map (lead T A.i B.i))) := by
  have hm := s.mixed ν ρ H J₀ hI hJ I₁ hy (by linarith [s.pos])
  have hd := (hh.derivative (squareCosts μ) H X).derivative (squareCosts μ) H Y
  rw [show 1-3*ε/2 = 3-5*ε/2-1-(1-ε) by ring]
  simpa only [add_sub_cancel_left] using hm.sub (squareCosts μ) hd

end Slow

end QINilpotent.PaperI.Powers
