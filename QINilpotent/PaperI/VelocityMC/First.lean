module

public import QINilpotent.PaperI.VelocityMC.Test

/-! First variation of the terms in the tested identity. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d} (v : F.Velocity e θ)
variable (r : F.Acts S) (strong : S.Strong)
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] (law : smoothLaw e)
variable {u : Hilbert μ} (hu : S.Smooth e u)

include law

omit [FiniteDimensional ℝ L] [IsTopologicalGroup H] [FiniteDimensional ℝ M]
  [IsProbabilityMeasure μ] in
theorem test_direction (a b : L) (u : Hilbert μ) :
    HasDerivAt (fun t : ℝ => S.D e (e.Ad (e.exp (t • a)) b) u) (S.D e (e.ad a b) u) 0 :=
  (gradient e (fun g => S.T g u) 1).hasFDerivAt.comp_hasDerivAt 0
    (ExpChart.ad_deriv_apply law a b)

include v in
omit [FiniteDimensional ℝ L] [IsTopologicalGroup H] in
theorem Velocity.row_test (l : Dual ℝ M) (a b : L) (u : Hilbert μ) :
    HasDerivAt (fun t : ℝ =>
      ⟪F.row l (e.exp (t • a)),S.D e (e.Ad (e.exp (t • a)) b) u⟫)
      ⟪θ a l,S.D e b u⟫ 0 := by
  simpa only [zero_smul,e.zero,e.Ad_one,F.row_one,inner_zero_left,zero_add] using
    (v.origin a l).inner ℝ (test_direction (S := S) law a b u)

include hu in
omit [FiniteDimensional ℝ L] [IsProbabilityMeasure μ] [IsTopologicalGroup G] in
theorem inverse_test (a : L) (x : Hilbert μ) :
    HasDerivAt (fun t : ℝ => ⟪x,S.T (e.exp (t • a))⁻¹ u⟫) (-⟪x,S.D e a u⟫) 0 := by
  simpa only [inner_zero_left,add_zero,inner_neg_right] using
    (hasDerivAt_const (0:ℝ) x).inner ℝ (hu.inverse law a)

omit [FiniteDimensional ℝ M] [IsProbabilityMeasure μ] in
theorem moving_test (θ : L →ₗ[ℝ] Values M (Hilbert μ)) (l : Dual ℝ M) (a b : L)
    (u : Hilbert μ) :
    HasDerivAt (fun t : ℝ => ⟪θ (e.Ad (e.exp (t • a)) b) l,u⟫) ⟪θ (e.ad a b) l,u⟫ 0 := by
  have hh := (θ.flip l).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (ExpChart.ad_deriv_apply law a b)
  simpa only [inner_zero_right,zero_add] using! hh.inner ℝ (hasDerivAt_const (0:ℝ) u)

end Cocycle

end QINilpotent.PaperI.Scaling
