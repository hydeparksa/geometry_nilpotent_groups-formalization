module

public import QINilpotent.PaperI.MovingFibre.Power

/-! Subtract only the character of the distinguished letter. The increments on the other letters are unchanged. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (W : Free.Model V n) (b : Basis ι ℝ V) (j : ι)

noncomputable def adjusted (f : W.G → ℝ) (a : ℝ) (x : W.G) :=
  f x - a * b.coord j (W.H.horizontal.p x)

def Slow (f : W.G → ℝ) (a ν B : ℝ) :=
  ∀ x t, |f (x * W.H.horizontal.lift (t • b j)) - f x - t*a| ≤ B * (1+|t|)^(1-ν)

theorem adjusted_increment (f : W.G → ℝ) (a : ℝ) (x : W.G) (v : V) :
    adjusted W b j f a (x * W.H.horizontal.lift v) - adjusted W b j f a x =
      f (x * W.H.horizontal.lift v) - f x - b.coord j v * a := by
  have pr : W.H.horizontal.p (W.H.horizontal.lift v) = v := W.H.horizontal.proj _
  rw [adjusted,adjusted,W.H.horizontal.add,pr,map_add]
  ring

theorem raw_increment {f : W.G → ℝ} {K : ℝ≥0} (lip : LipschitzWith K f)
    (x : W.G) (v : V) :
    |f (x * W.H.horizontal.lift v) - f x| ≤ K * ‖v‖ := by
  rw [← Real.dist_eq,dist_comm]
  apply (lip.dist_le_mul _ _).trans
  apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
  have eq := dist_mul_left x 1 (W.H.horizontal.lift v)
  rw [mul_one] at eq
  exact eq.le.trans (W.dist_lift v)

variable [Fintype ι]

theorem expanded_step {ν B : ℝ} (hp : 0 < ν) (hn : ν < 1) (hB : 0 ≤ B) (K : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : W.G → ℝ} {a : ℝ}, LipschitzWith K f → Slow W b j f a ν B →
    ∀ r : ℝ, 1 ≤ r → ∀ x z, z ∈ Powers.steps W.e (fun k => W.i (b k)) →
      |adjusted W b j f a (x * expand W b j r (r^(gain n ν)) z) - adjusted W b j f a x| ≤
        C * r^(1-gain n ν) := by
  let L := ∑ k, ‖b k‖
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨B * 2^(1-ν) + K*L,by positivity,?_⟩
  intro f a lip slow r hr x z hz
  have hr' := zero_lt_one.trans_le hr
  rcases hz with rfl|hz
  · rw [map_one,mul_one,sub_self,abs_zero]
    positivity
  obtain ⟨k,s,hs,rfl⟩ := mem_iUnion.mp hz
  rw [expand_line]
  by_cases h : k = j
  · rw [h,axis_self,smul_smul (r / _),smul_smul,adjusted_increment,
      map_smul (b.coord j),Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same,
      smul_eq_mul,mul_one]
    refine (slow _ _).trans ?_
    have hl := long_side hr (abs_le.mpr hs) n hp hn
    rw [add_mul,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hl hB).trans (le_add_of_nonneg_right (by positivity))
  · rw [axis_other b j h,smul_smul,adjusted_increment,map_smul (b.coord j),
      Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_of_ne (Ne.symm h),smul_zero,
      zero_mul,sub_zero]
    refine (raw_increment W lip _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    have le : ‖b k‖ ≤ L :=
      Finset.single_le_sum (f := fun i => ‖b i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
    have hl := mul_le_mul (short_side hr' (abs_le.mpr hs) (gain n ν))
      le (norm_nonneg _) (by positivity)
    rw [add_mul]
    exact (mul_le_mul_of_nonneg_left hl K.coe_nonneg).trans
      ((show (K:ℝ)*(r^(1-gain n ν)*L) = K*L*r^(1-gain n ν) by ring).le.trans
        (le_add_of_nonneg_left (by positivity)))

end QINilpotent.PaperI.Moving
