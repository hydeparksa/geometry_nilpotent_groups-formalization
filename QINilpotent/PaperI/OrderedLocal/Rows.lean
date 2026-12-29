module

public import QINilpotent.PaperI.OrderedLocal.System

/-! Read the measured Hessian rows in the coordinates of the regular
quotient and of the missing block. Radical inputs disappear from
the distinguished first equations. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {F : Transport.Frame T ι}
    {α : Type*}
open Traces Transport

noncomputable def slot (T : Triple U ℝ) (x y : U) : Dual ℝ U := (T.T x).flip y

theorem slot_apply (x y v : U) : slot T x y v = T.T x v y := rfl

theorem slot_regular (F : Transport.Frame T ι) {x y : U}
    (reg : ∀ r ∈ radical T, T.T x r y = 0) :
    slot T x y = ∑ j, T.T x (F.e j) y • F.x j := by
  apply LinearMap.ext
  intro v
  rw [slot_apply]
  have z := reg _ (remainder_mem F v)
  rw [remainder,LinearMap.sub_apply,LinearMap.id_apply,map_sub,LinearMap.sub_apply,
    sub_eq_zero] at z
  rw [z,regularPart_apply,_root_.map_sum,LinearMap.sum_apply,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]

theorem slot_radical (red : Reduced T) {x y : U} (hx : x ∈ radical T)
    (hy : y ∈ radical T) : slot T x y = 0 :=
  LinearMap.ext fun v => red x hx v y hy

theorem slot_unit (F : Transport.Frame T ι) (j : ι) : slot T (F.e j) F.d = F.x j :=
  LinearMap.ext fun v => unit_formula F j v

theorem slot_square (F : Transport.Frame T ι) (j : ι) (l : Have F) :
    slot T (F.e j) (square F l) = if j = l then F.x j else 0 := by
  apply LinearMap.ext
  intro v
  rw [slot_apply,passive_formula F (square_passive F _),diagonal_apply,square_diag F l.property]
  split <;> simp

theorem slot_first (red : Reduced T) (A : FrameList F α) (l : Have F) (a : α) :
    slot T (F.e l) (A.mark a) = ∑ j, T.T (F.e l) (F.e j) (A.mark a) • F.x j := by
  apply slot_regular
  intro r hr
  rcases A.cover a with ha | ⟨j,rfl⟩
  · exact red.lrr _ hr ha
  have ne : l.val ≠ j.val := fun e => j.property (e ▸ l.property)
  rw [A.section_eq,T.skew,block_left F hr l.property ne,neg_zero]

theorem slot_second (F : Transport.Frame T ι) (j k : Miss F) :
    slot T (F.e j) (F.e k) =
      (∑ l, T.T (F.e j) (F.e l) (F.e k) • F.x l) -
        ∑ l, entry F j k l • read F l := by
  apply LinearMap.ext
  intro v
  rw [slot_apply,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,smul_eq_mul]
  rw [← entry_expansion,block_apply]
  conv_lhs => rw [← regularPart_add F v,map_add,LinearMap.add_apply,T.skew _ (remainder F v)]
  rw [sub_eq_add_neg,regularPart_apply,_root_.map_sum,LinearMap.sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,mul_comm]

end Ordered

end QINilpotent.PaperI
