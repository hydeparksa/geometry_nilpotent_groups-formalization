module

public import QINilpotent.PaperI.MovingSmooth.Window

/-! One derivative evaluates a character at the chosen direction. A second derivative annihilates it. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (W : Free.Model V n)
    [MeasurableSpace W.G] [BorelSpace W.G] (μ : Measure W.G)
    [IsHaarMeasure μ] [IsInvInvariant μ] [IsMulRightInvariant μ]

variable [FiniteDimensional ℝ V]

noncomputable def character (p : Dual ℝ V) (x : W.G) := p (W.H.horizontal.p x)

omit [MeasurableSpace W.G] [BorelSpace W.G] in
theorem character_cont (p : Dual ℝ V) : Continuous (character W p) :=
  p.continuous_of_finiteDimensional.comp W.H.horizontal.cont

omit [MeasurableSpace W.G] [BorelSpace W.G] [FiniteDimensional ℝ V] in
theorem character_line (p : Dual ℝ V) (u : V) (y : W.G) (t : ℝ) :
    character W p (W.e.exp (t • W.i u) * y) = t * p u + character W p y := by
  rw [character,character,W.H.horizontal.add,← map_smul W.i,W.H.horizontal_exp,
    W.H.first_incl,map_add,map_smul,smul_eq_mul]

omit [IsMulRightInvariant μ] in
theorem cut_character (φ : Kernel W.e) (v : V) (p : Dual ℝ V) :
    test μ (cut W v φ) (character W p) = (∫ y, φ.val y ∂μ) * p v := by
  have hd := left_deriv μ W.H.smooth φ (W.i v) (character_cont W p)
  have he (t : ℝ) : test μ φ (fun y => character W p (W.e.exp (t • W.i v) * y)) =
      (∫ y, φ.val y ∂μ) * (t * p v) + test μ φ (character W p) := by
    simp_rw [character_line]
    rw [test_add μ φ continuous_const (character_cont W p),test_const]
  simp_rw [he] at hd
  refine hd.unique ?_
  simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (p v)).const_mul
    (∫ y, φ.val y ∂μ)).add_const (test μ φ (character W p))

theorem double_cut (φ : Kernel W.e) (u v : V) (p : Dual ℝ V)
    {r : ℝ} (hr : 0 < r) (x : W.G) :
    smoothAt W μ (cut W v (cut W u φ)) r (character W p) x = 0 := by
  have he (y : W.G) : character W p (x * W.D.δ r y) = character W p x + r * character W p y := by
    rw [character,character,character,W.H.horizontal.add,W.H.horizontal.scale hr,
      map_add,map_smul,smul_eq_mul]
  simp only [smoothAt,he]
  have hc : Continuous (fun y => r * character W p y) := continuous_const.mul (character_cont W p)
  rw [test_add μ _ continuous_const hc,test_const,
    test_mul,cut_character,cut_zero,cut_zero]
  ring

theorem smooth_adjusted {ι : Type*} (b : Basis ι ℝ V) (j : ι) (φ : Kernel W.e) (u v : V)
    {r : ℝ} (hr : 0 < r) (x : W.G) {f : W.G → ℝ} (hf : Continuous f) (a : ℝ) :
    smoothAt W μ (cut W v (cut W u φ)) r (adjusted W b j f a) x =
      smoothAt W μ (cut W v (cut W u φ)) r f x := by
  let ψ := cut W v (cut W u φ)
  let d (y : W.G) := x * W.D.δ r y
  have hd : Continuous d := continuous_const.mul (W.D.continuous hr)
  change test μ ψ (fun y => f (d y) - a * character W (b.coord j) (d y)) =
    test μ ψ (fun y => f (d y))
  have hs : test μ ψ (fun y => character W (b.coord j) (d y)) = 0 :=
    double_cut W μ _ _ _ _ hr x
  exact (test_sub μ ψ (hf.comp hd)
    (continuous_const.mul ((character_cont W (b.coord j)).comp hd))).trans
      (by simp only [Function.comp_def,Pi.mul_def,test_mul,hs,mul_zero,sub_zero])

end QINilpotent.PaperI.Moving
