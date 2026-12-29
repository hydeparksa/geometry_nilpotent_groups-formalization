module

public import QINilpotent.PaperI.OrderedFrame.Coordinates

/-! Linear readings are determined on the fixed lifts and the radical.
The rows paired with a coordinate square have a useful exact formula. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Traces Transport


namespace Ordered

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (F : Transport.Frame T ι)

noncomputable def diagonal (i : ι) : Dual ℝ U := T.T (F.e i) (F.e i)

theorem diagonal_apply (i : ι) (v : U) : diagonal F i v = T.T (F.e i) (F.e i) v := rfl

theorem regular_zero {v : U} (hz : ∀ i, F.x i v = 0) : v ∈ radical T := by
  simpa only [hz,zero_smul,Finset.sum_const_zero,sub_zero] using F.span v

theorem on_frame {W : Type*} [AddCommGroup W] [Module ℝ W] {a b : U →ₗ[ℝ] W}
    (lift : ∀ i, a (F.e i) = b (F.e i)) (res : ∀ r ∈ radical T, a r = b r) : a = b := by
  apply LinearMap.ext
  intro v
  rw [← regularPart_add F v,map_add,map_add,res _ (remainder_mem F v),regularPart_apply]
  simp only [map_sum,map_smul,lift]

theorem row_formula {r : U} (i : ι) (v : U)
    (diag : ∀ j, i ≠ j → T.T (F.e i) (F.e j) r = 0)
    (er : T.T (F.e i) (remainder F v) r = 0) :
    T.T (F.e i) v r = F.x i v * diagonal F i r := by
  conv_lhs => rw [← regularPart_add F v]
  rw [map_add,LinearMap.add_apply,er,add_zero,regularPart_apply,map_sum,LinearMap.sum_apply]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rfl
  · intro j _ hj
    rw [diag _ (Ne.symm hj), mul_zero]
  · simp

theorem passive_formula {r : U} (hr : r ∈ T.first) (i : ι) (v : U) :
    T.T (F.e i) v r = F.x i v * diagonal F i r := by
  have er : T.T (F.e i) (remainder F v) r = 0 := by
    have d := T.cyclic (F.e i) (remainder F v) r
    rw [T.mem_first.mp hr,add_zero,T.skew (remainder F v),remainder_mem F v _ _ hr,
      neg_zero,add_zero] at d
    exact d
  exact row_formula F i v (F.diagonal _ hr i) er

theorem square_formula {i : ι} (hi : Available F i) (v : U) :
    T.T (F.e i) v (square F i) = F.x i v := by
  rw [passive_formula F (square_passive F i),diagonal_apply,square_diag F hi]
  simp

theorem unit_formula (i : ι) (v : U) : T.T (F.e i) v F.d = F.x i v := by
  rw [passive_formula F F.passive,diagonal_apply,F.unit]
  simp

theorem row_block (h : Reduced T) {r : U} (hr : r ∈ radical T) {i : ι} (hi : Available F i) (v : U) :
    T.T (F.e i) v r = F.x i v * diagonal F i r := by
  exact row_formula F i v (fun _ => block_left F hr hi) (h.lrr _ (remainder_mem F v) hr)

end Ordered

end QINilpotent.PaperI
