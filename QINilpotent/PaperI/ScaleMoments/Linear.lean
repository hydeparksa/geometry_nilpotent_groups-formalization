module

public import QINilpotent.PaperI.ScaleMoments.NormLimit

/-! Linear operations on fields with limits in all moments. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω E F I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : I → Ω → E} {h : I → Ω → F}
    {l : Filter I} {m : Filter J} {a b : E} {d : F} {p : ℝ≥0∞}
variable [IsProbabilityMeasure μ]

namespace MomentLimit

theorem add (s : MomentLimit μ l f a) (t : MomentLimit μ l g b) :
    MomentLimit μ l (fun i ω => f i ω + g i ω) (a+b) := by
  refine ⟨(s.mem.and t.mem).mono (fun _ h => h.1.add h.2),fun p hp ht => ?_⟩
  have hh := (s.dist p hp ht).add (t.dist p hp ht)
  rw [add_zero] at hh
  apply squeeze_zero' (Eventually.of_forall fun _ => lpNorm_nonneg) _ hh
  filter_upwards [s.mem] with i hi
  simp only [add_sub_add_comm]
  exact lpNorm_add_le ((hi.sub (.const _)) p ht) hp

theorem sub (s : MomentLimit μ l f a) (t : MomentLimit μ l g b) :
    MomentLimit μ l (fun i ω => f i ω - g i ω) (a-b) := by
  refine ⟨(s.mem.and t.mem).mono (fun _ h => h.1.sub h.2),fun p hp ht => ?_⟩
  have hh := (s.dist p hp ht).add (t.dist p hp ht)
  rw [add_zero] at hh
  apply squeeze_zero' (Eventually.of_forall fun _ => lpNorm_nonneg) _ hh
  filter_upwards [s.mem] with i hi
  simp only [sub_sub_sub_comm]
  exact lpNorm_sub_le ((hi.sub (.const _)) p ht) hp

theorem sum {ι : Type*} (s : Finset ι) {x : ι → I → Ω → E} {y : ι → E}
    (h : ∀ i ∈ s, MomentLimit μ l (x i) (y i)) :
    MomentLimit μ l (fun j ω => ∑ i ∈ s, x i j ω) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self _ _)) (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem clm (s : MomentLimit μ l f a) (A : E →L[ℝ] F) :
    MomentLimit μ l (fun i ω => A (f i ω)) (A a) := by
  refine ⟨s.mem.mono (fun _ h => h.clm A),fun p hp ht => ?_⟩
  have hh := (s.dist p hp ht).const_mul ‖A‖
  rw [mul_zero] at hh
  apply squeeze_zero' (Eventually.of_forall fun _ => lpNorm_nonneg) _ hh
  filter_upwards [s.mem] with i hi
  simp only [← map_sub]
  exact lp_clm (hi.sub (.const _)) A ht

theorem linear [FiniteDimensional ℝ E] (s : MomentLimit μ l f a) (A : E →ₗ[ℝ] F) :
    MomentLimit μ l (fun i ω => A (f i ω)) (A a) := s.clm A.toContinuousLinearMap

theorem pair (s : MomentLimit μ l f a) (t : MomentLimit μ l h d) :
    MomentLimit μ l (fun i ω => (f i ω,h i ω)) (a,d) := by
  simpa only [ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,
    add_zero,zero_add] using (s.clm (ContinuousLinearMap.inl ℝ E F)).add
      (t.clm (ContinuousLinearMap.inr ℝ E F))

end MomentLimit

end QINilpotent.PaperI.Scaling
