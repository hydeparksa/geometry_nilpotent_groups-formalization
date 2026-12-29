module

public import QINilpotent.PaperI.ListScale.Cotlar

/-! Spatial shifts preserve the order, absolute value and constants of the
Hilbert lattice. All assertions hold separately for each shift. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G Ω : Type*} [Group G] [MeasurableSpace Ω] {μ : Measure Ω}
    {x y : Hilbert μ} {S : Action G (Hilbert μ)} (P : Spatial S)

namespace Spatial

include P

theorem mono (g : G) (h : x ≤ y) : S.T g x ≤ S.T g y := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [P.apply g x,P.apply g y,(P.mp g).quasiMeasurePreserving.ae ((Lp.coeFn_le _ _).mpr h)] with ω a b c
  rw [a,b]
  exact c

theorem nonneg (g : G) (h : 0 ≤ x) : 0 ≤ S.T g x := by
  simpa only [map_zero] using P.mono g h

theorem abs (g : G) (x : Hilbert μ) : |S.T g x| = S.T g |x| := by
  apply Lp.ext
  filter_upwards [P.apply g x,P.apply g |x|,(P.mp g).quasiMeasurePreserving.ae (Lp.coeFn_abs x),Lp.coeFn_abs (S.T g x)]
    with ω a b c d
  rw [d,a,b]
  exact c.symm

theorem const [IsFiniteMeasure μ] (g : G) (c : ℝ) :
    S.T g (Lp.const 2 μ c) = Lp.const 2 μ c := by
  apply Lp.ext
  filter_upwards [P.apply g (Lp.const 2 μ c),Lp.coeFn_const 2 μ c,
    (P.mp g).quasiMeasurePreserving.ae (Lp.coeFn_const 2 μ c)] with ω a b c
  rw [a,b]
  exact c

theorem moment (g : G) (hx : HasMoments μ (x : Ω → ℝ)) :
    HasMoments μ (S.T g x : Ω → ℝ) := P.all g hx

theorem le_shift (g : G) {c : ℝ}
    (h : |S.T g⁻¹ x - x| ≤ c • y) :
    |x - S.T g x| ≤ c • S.T g y := by
  have e := P.mono g h
  rwa [← P.abs,map_sub,S.apply_inv,map_smul] at e

end Spatial

end QINilpotent.PaperI.Scaling
