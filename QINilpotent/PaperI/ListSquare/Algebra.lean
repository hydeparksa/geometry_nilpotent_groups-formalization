module

public import QINilpotent.PaperI.ListSquare.Basic

/-! Elementary operations on the majorants in eq:high. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B C : ℕ → Ω → ℝ} {U V : Ω → ℝ} {p : ℝ≥0∞}

theorem PolyMoments.zero (μ : Measure Ω) : PolyMoments μ (fun _ => (0 : ℝ)) :=
  ⟨fun _ _ => MemLp.zero,(PolynomialCost.const 0).mono fun _ _ _ => by simp⟩

namespace Square

theorem zero : Square μ (fun _ _ => 0) :=
  ⟨fun _ _ _ => MemLp.zero,_,PolyMoments.zero μ,fun s => by simp⟩

theorem abs (h : Square μ B) : Square μ (fun n ω => |B n ω|) :=
  h.of_le (fun n => (h.all n).meas.norm)
    (fun _ => Eventually.of_forall fun _ => (abs_abs _).le)

theorem congr (h : Square μ B) (e : ∀ n, B n =ᵐ[μ] C n) : Square μ C :=
  h.of_le (fun n => ((h.all n).congr (e n)).meas)
    (fun n => (e n).mono fun _ d => (congrArg _ d.symm).le)

theorem add (h : Square μ B) (k : Square μ C) : Square μ (fun n ω => B n ω + C n ω) := by
  obtain ⟨U,hU,b⟩ := h.majorant
  obtain ⟨V,hV,c⟩ := k.majorant
  refine ⟨fun n => (h.all n).add (k.all n),_,(hU.abs.add hV.abs).scale 2,fun s => ?_⟩
  filter_upwards [b s,c s] with ω hb hc
  calc
    _ ≤ ∑ n ∈ s, (2 * B n ω ^ 2 + 2 * C n ω ^ 2) :=
      Finset.sum_le_sum fun n _ => by nlinarith [sq_nonneg (B n ω - C n ω)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      nlinarith [sq_abs (U ω),sq_abs (V ω),mul_nonneg (abs_nonneg (U ω)) (abs_nonneg (V ω))]

theorem scale (h : Square μ B) (c : ℝ) : Square μ (fun n ω => c * B n ω) := by
  obtain ⟨U,hU,b⟩ := h.majorant
  refine ⟨fun n _ ht => (h.all n _ ht).const_smul c,_,hU.scale c,fun s => ?_⟩
  filter_upwards [b s] with ω hb
  simp only [mul_pow,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

theorem mul (h : Square μ B) (ha : PolyMoments μ U) :
    Square μ (fun n ω => U ω * B n ω) := by
  obtain ⟨V,hV,b⟩ := h.majorant
  refine ⟨fun n => ha.all.smul (h.all n),_,ha.smul hV,fun s => ?_⟩
  filter_upwards [b s] with ω hb
  simp only [smul_eq_mul,mul_pow,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

theorem sum {ι : Type*} (s : Finset ι) {x : ι → ℕ → Ω → ℝ}
    (h : ∀ i ∈ s, Square μ (x i)) :
    Square μ (fun n ω => ∑ i ∈ s, x i n ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact .add (h j (Finset.mem_insert_self _ _)) (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

end Square

namespace BoundedSeq

theorem zero : BoundedSeq μ (fun _ _ => 0) :=
  Square.zero.bounded

theorem abs (h : BoundedSeq μ B) : BoundedSeq μ (fun n ω => |B n ω|) :=
  h.of_le (fun n => (h.all n).meas.norm)
    (fun _ => Eventually.of_forall fun _ => (abs_abs _).le)

theorem congr (h : BoundedSeq μ B) (e : ∀ n, B n =ᵐ[μ] C n) : BoundedSeq μ C :=
  h.of_le (fun n => ((h.all n).congr (e n)).meas)
    (fun n => (e n).mono fun _ d => (congrArg _ d.symm).le)

theorem add (h : BoundedSeq μ B) (k : BoundedSeq μ C) :
    BoundedSeq μ (fun n ω => B n ω + C n ω) := by
  obtain ⟨_,hK,b⟩ := h.bound
  obtain ⟨_,hL,c⟩ := k.bound
  refine ⟨fun n => (h.all n).add (k.all n),_,hK.add hL,fun n p hp ht => ?_⟩
  exact (lpNorm_add_le (h.all n p ht) (le_trans (by norm_num) hp)).trans
    (add_le_add (b n p hp ht) (c n p hp ht))

theorem scale (h : BoundedSeq μ B) (c : ℝ) : BoundedSeq μ (fun n ω => c * B n ω) := by
  obtain ⟨_,hK,b⟩ := h.bound
  refine ⟨fun n _ ht => (h.all n _ ht).const_smul c,_,hK.scale (abs_nonneg c),
    fun n p hp ht => ?_⟩
  exact (lp_scalar p c (B n)).le.trans (mul_le_mul_of_nonneg_left (b n p hp ht) (abs_nonneg c))

theorem sum {ι : Type*} (s : Finset ι) {x : ι → ℕ → Ω → ℝ}
    (h : ∀ i ∈ s, BoundedSeq μ (x i)) :
    BoundedSeq μ (fun n ω => ∑ i ∈ s, x i n ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact .add (h j (Finset.mem_insert_self _ _)) (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

end BoundedSeq

end QINilpotent.PaperI.Scaling
