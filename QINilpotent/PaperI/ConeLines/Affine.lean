module

public import QINilpotent.PaperI.ConeWeights.Top
public import QINilpotent.PaperI.Cones.Quotient

/-! A Lipschitz function with a vanishing pure weak derivative is affine on every parallel line. Moving test functions avoid any exceptional lines. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology MeasureTheory Measure NNReal

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    [IsIsometricSMul G G] {K : ℝ≥0}
    [MeasurableSpace G] [BorelSpace G] {ρ : Measure G}
    [IsFiniteMeasureOnCompacts ρ] [IsMulRightInvariant ρ] [IsOpenPosMeasure ρ]
    {law : smoothLaw e}

theorem power_affine {f : C(G, ℝ)} (hf : LipschitzWith K f) (v : V)
    (h : Power (horizontal law univ P.incl v) (regular ρ e univ f)) (x : G) (s : ℝ) :
    f (x * e.exp (s • P.incl v)) - f x = s • (f (x * P.lift v) - f x) := by
  let X := weakField law univ (P.incl v)
  let F := regular ρ e univ f
  have move : moves law (P.incl v) F := moving_test ρ law f _
  obtain ⟨m,zero⟩ := h
  have z : (X^m) (X F) = 0 := by
    rw [← mul_apply_eq_comp,← pow_succ,pow_succ',mul_apply_eq_comp]
    exact (congrArg X zero).trans (map_zero _)
  have diff (t : ℝ) :
      regular ρ e univ (right f (e.exp (t • P.incl v)) - f) = t • X F := by
    apply LinearMap.ext
    intro φ
    have d := move φ
    simp only [move.field.constant (derivative_bounded P ρ law hf v) z] at d
    have a := affine_line d t
    rw [shift_zero] at a
    unfold F at a
    rw [right_pair] at a
    rw [map_sub]
    exact a
  have q : right f (e.exp (s • P.incl v)) - f = s • (right f (P.lift v) - f) := by
    apply regular_injective ρ (e := e)
    have one := diff 1
    rw [one_smul,one_smul] at one
    rw [diff,map_smul,Horizontal.lift,one]
  exact DFunLike.congr_fun q x

end QINilpotent.PaperI.Cones
