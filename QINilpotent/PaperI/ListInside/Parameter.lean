module

public import QINilpotent.PaperI.ListInside.Partial

/-! Compact parameter spaces and uniformly Lipschitz factors for the
iterated integral representation. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

structure Parameter where
  T : Type
  [metric : MetricSpace T]
  [compact : CompactSpace T]
  [space : MeasurableSpace T]
  [borel : BorelSpace T]
  κ : Measure T
  [finite : IsFiniteMeasure κ]

attribute [instance] Parameter.metric Parameter.compact Parameter.space
    Parameter.borel Parameter.finite

noncomputable def Parameter.point : Parameter where
  T := Unit
  κ := Measure.dirac ()

noncomputable def Parameter.more (P : Parameter) (B : ℝ) : Parameter where
  T := Icc (-B) B × P.T
  κ := (segmentMeasure B).prod P.κ

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {B : ℝ} {P : Parameter}

structure Factors (P : Parameter) (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] where
  F : P.T → L → ℝ
  cont : Continuous (Function.uncurry F)
  C : ℝ
  pos : 0 ≤ C
  bound : ∀ t x, |F t x| ≤ C
  lip : ∀ t x y, |F t x - F t y| ≤ C * ‖x - y‖

noncomputable def ramp (l : L →L[ℝ] ℝ) (t : Icc (-B) B) (x : L) :=
  min (max (l x - t.val) 0) (2*B)

theorem ramp_bound (l : L →L[ℝ] ℝ) (t : Icc (-B) B) (x : L) :
    |ramp l t x| ≤ 2*B := by
  have b : 0 ≤ B := by linarith [t.property.1,t.property.2]
  rw [ramp,abs_of_nonneg (le_min (le_max_right _ _) (by positivity))]
  exact min_le_right _ _

theorem ramp_lip (l : L →L[ℝ] ℝ) (t : Icc (-B) B) (x y : L) :
    |ramp l t x - ramp l t y| ≤ ‖l‖ * ‖x-y‖ := by
  have b (x y z : ℝ) : |min x z - min y z| ≤ |x-y| := by
    have e := abs_max_sub_max_le_abs (-x) (-y) (-z)
    have c (a b : ℝ) : max (-a) (-b) = -min a b := by
      rcases le_total a b with h|h
      · rw [min_eq_left h,max_eq_left (neg_le_neg h)]
      rw [min_eq_right h,max_eq_right (neg_le_neg h)]
    simpa only [c,neg_sub_neg,abs_sub_comm y x,abs_sub_comm (min y z) (min x z)] using e
  rw [ramp,ramp]
  apply (b _ _ _).trans
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_right,← l.map_sub,← Real.norm_eq_abs]
  exact l.le_opNorm _

theorem ramp_eq (l : L →L[ℝ] ℝ) (t : Icc (-B) B) {x : L} (hx : l x ∈ Icc (-B) B) :
    ramp l t x = max (l x - t.val) 0 := by
  rw [ramp,min_eq_left]
  exact max_le (by linarith [hx.2,t.property.1]) (by linarith [hx.1,hx.2])

noncomputable def Factors.one : Factors Parameter.point L where
  F _ _ := 1
  cont := continuous_const
  C := 1
  pos := zero_le_one
  bound _ _ := by simp
  lip _ _ _ := by simp

theorem bounded_product {a b c d A B U V r : ℝ}
    (ha : |a| ≤ A) (hd : |d| ≤ B) (hf : |a-b| ≤ U*r) (hg : |c-d| ≤ V*r) :
    |a*c-b*d| ≤ (A*V + U*B)*r := by
  rw [show a*c-b*d = a*(c-d)+(a-b)*d by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul ha hg (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hf hd (abs_nonneg _) ((abs_nonneg _).trans hf))).trans_eq (by ring)

noncomputable def Factors.more (f : Factors P L) (l : L →L[ℝ] ℝ) (hB : 0 ≤ B) :
    Factors (P.more B) L where
  F := fun t x => ramp l t.1 x * f.F t.2 x
  cont := by
    change Continuous (fun t : (Icc (-B) B × P.T) × L => ramp l t.1.1 t.2 * f.F t.1.2 t.2)
    apply Continuous.mul _ (f.cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    unfold ramp
    fun_prop
  C := 2*B*f.C + ‖l‖*f.C
  pos := by have := f.pos; positivity
  bound t x := by
    rw [abs_mul]
    exact (mul_le_mul (ramp_bound _ _ _) (f.bound _ _) (abs_nonneg _) (by positivity)).trans
      (le_add_of_nonneg_right (mul_nonneg (norm_nonneg l) f.pos))
  lip t x y := bounded_product (ramp_bound _ _ _) (f.bound _ _) (ramp_lip _ _ _ _) (f.lip _ _ _)

end QINilpotent.PaperI.Transfer
