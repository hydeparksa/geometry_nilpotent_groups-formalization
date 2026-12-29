module

public import QINilpotent.PaperI.OrderedFrame.Decomposition

/-! Paper I §13. Once the terms on three distinct indices are gone,
the old diagonal readings already give the dual rows of the new section. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Traces Transport


namespace Ordered

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (F : Transport.Frame T ι)

def DistinctZero : Prop :=
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k → T.T (F.e i) (F.e j) (F.e k) = 0

noncomputable def wedge (x p : Dual ℝ U) : U →ₗ[ℝ] Dual ℝ U :=
  x.smulRight p - p.smulRight x

theorem wedge_apply (x p : Dual ℝ U) (v w : U) :
    wedge x p v w = x v * p w - p v * x w := rfl

theorem tensor_section (zero : DistinctZero F) (i j k : ι) :
    T.T (F.e i) (F.e j) (F.e k) =
      wedge (F.x i) (diagonal F i) (F.e j) (F.e k) := by
  rw [wedge_apply,diagonal_apply,diagonal_apply,F.eval,F.eval]
  by_cases a : j = k
  · subst k
    have hh := T.skew (F.e i) (F.e j) (F.e j)
    linarith
  by_cases b : i = j
  · subst j
    simp [a]
  by_cases d : i = k
  · subst k
    rw [T.skew]
    simp [b]
  simp [zero i j k b a d,b,d]

theorem tensor_row (h : Reduced T) (all : ∀ i, Available F i)
    (zero : DistinctZero F) (i : ι) :
    T.T (F.e i) = wedge (F.x i) (diagonal F i) := by
  apply on_frame F
  · intro j
    apply on_frame F (tensor_section F zero i j)
    intro r hr
    rw [row_block F h hr (all i),wedge_apply,F.vanish i _ hr,mul_zero,sub_zero]
  · intro r hr
    apply LinearMap.ext
    intro w
    rw [T.skew,row_block F h hr (all i),wedge_apply,F.vanish i _ hr,zero_mul,zero_sub,mul_comm]

theorem tensor (h : Reduced T) (all : ∀ i, Available F i)
    (zero : DistinctZero F) (v w z : U) :
    T.T v w z = ∑ i, F.x i v * (F.x i w * diagonal F i z - F.x i z * diagonal F i w) := by
  have hp := remainder_mem F v
  rw [radical_eq F h all] at hp
  conv_lhs => rw [← regularPart_add F v,map_add T.T,LinearMap.add_apply,LinearMap.add_apply,
    T.mem_first.mp hp,add_zero,regularPart_apply,map_sum]
  simp only [LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    tensor_row F h all zero,wedge_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Ordered

end QINilpotent.PaperI
