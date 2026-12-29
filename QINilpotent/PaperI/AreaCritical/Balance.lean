module

public import QINilpotent.PaperI.AreaCritical.Mixed

/-! The two scaled derivatives have the same total height. Keeping both normalisations explicit fixes the relative sign of the horizontal term. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open PaperII Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak
open Estimates Transfer Areas Measure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {Y Z : L} {a s : ℝ} {x : Hilbert μ} {f : G → Hilbert μ}
    {p d : ℕ → Hilbert μ}

theorem balance_height {d a : ℝ} (n : ℕ) :
    ((2^n:ℝ)^d)⁻¹ * (2^n:ℝ)^a = ((2^n:ℝ)^(d-a))⁻¹ := by
  rw [Real.rpow_sub (by positivity),div_eq_mul_inv,mul_inv,inv_inv]

theorem balance_scaled (a s : ℝ) (n : ℕ) {x y z : Hilbert μ}
    (h : (2^n:ℝ)^a • x - (2^n:ℝ)^(2*s) • y = -((2^n:ℝ)^a • z)) :
    -(((2^n:ℝ)^s)⁻¹ • x) - -(((2^n:ℝ)^(a-s))⁻¹ • y) =
      - -(((2^n:ℝ)^s)⁻¹ • z) := by
  have he := congrArg (fun u : Hilbert μ => ((2^n:ℝ)^(a+s))⁻¹ • u) h
  simp only [smul_sub,smul_neg,smul_smul,balance_height,add_sub_cancel_left,
    show a+s-2*s = a-s by ring] at he
  rw [neg_sub_neg,← neg_sub,he]

variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} {S₀ : Action G (Hilbert μ)}
    {x₀ y y₀ : Hilbert μ} {g f₀ g₀ : G → Hilbert μ}
variable (k : Vertical e ν σ S S₀ Y Z s f f₀ x y)
    (j : Vertical e ν σ S S₀ Y Z s g g₀ x₀ y₀)
    (I : Letter e σ S Y a) (I₀ : Letter e σ S₀ Y a) (J : Letter e σ S Z (2*s))
variable [IsProbabilityMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] (law : smoothLaw e)

include k j I I₀ J in
set_option maxHeartbeats 800000 in
theorem Vertical.balance :
    D law Z (atHeight s (mixed ν σ I.spatial I.strong k.axis j.moments.all)) -
      D law Y (atHeight (a-s) (mixed ν σ I.spatial I.strong k.axis j.other.all)) =
    -D law Z (atHeight s (mixed ν σ I₀.spatial I₀.strong j.regular k.moments.all)) := by
  funext n
  apply LinearMap.ext
  intro φ
  have hx := shifted_regular σ I₀.spatial I₀.strong (show All x from k.moments.all) n
  have hy := shifted_regular σ I.spatial I.strong (show All x₀ from j.moments.all) n
  have hz := shifted_regular σ I.spatial I.strong (show All y₀ from j.other.all) n
  have he := (j.commute n).horizontal ν law (k.axis n) (j.full n)
    (hx.smul (continuous_const (y := (2^n:ℝ)^a)))
    (hy.smul (continuous_const (y := (2^n:ℝ)^a)))
    (hz.smul (continuous_const (y := (2^n:ℝ)^(2*s)))) (j.regular n)
    (I₀.derivative k.restricted n) (k.axis_zero J n) (k.velocity_zero J n)
    (J.derivative j.delta n) (I.derivative j.horizontal n) (J.derivative j.vertical n) φ
  rw [pair_scaled (k.axis n) hy,pair_scaled (k.axis n) hz,pair_scaled (j.regular n) hx] at he
  simp only [Pi.sub_apply,LinearMap.sub_apply,Pi.neg_apply,LinearMap.neg_apply,
    D_apply,atHeight_apply]
  exact balance_scaled a s n he

end QINilpotent.PaperI.Areas
