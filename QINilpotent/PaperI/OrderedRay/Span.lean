module

public import QINilpotent.PaperI.OrderedPure.Recover
public import QINilpotent.PaperI.OrderedExpansion.Readout

/-! Recovering coordinates inside a linear family of measured rows. We
check the matrix calculation against all linear functionals on the
quotient, so no inverse matrix or choice of a minor is needed. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Traces Transport


namespace Ordered

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {F : Transport.Frame T ι}
    {α : Type*} {r : ι} (M : Submodule ℝ (Dual ℝ U))

theorem slot_mem (red : Reduced T) (A : FrameList F α)
    (reg : ∀ j, F.x j ∈ M) (l : Have F) (a : α) : slot T (F.e l) (A.mark a) ∈ M := by
  rw [slot_first red]
  exact M.sum_mem fun j _ => M.smul_mem _ (reg j)

theorem pure_slot_mem (all : ∀ j, Available F j) {A : PureList r α} {m : α → U}
    (mark : A.mark F m) (reg : ∀ j : Rest r, F.x j ∈ M) (l : Rest r) (a : α) :
    slot T (F.e l) (m a) ∈ M := by
  rcases A.cover a with rfl|rfl|⟨j,rfl⟩
  · rw [mark.1,slot_original F all]
    exact M.sum_mem fun j _ => M.smul_mem _ (reg j)
  · rw [mark.2.1,slot_unit]
    exact reg l
  rw [mark.2.2,slot_square F _ ⟨j,all _⟩]
  split
  · exact reg l
  exact M.zero_mem

theorem diag_mem (l : Have F) (reg : ∀ j, F.x j ∈ M)
    (own : slot T (F.e l) (F.e l) ∈ M) : diagRead F l ∈ M := by
  rw [diagRead_formula]
  exact M.sub_mem (M.neg_mem own) (M.sum_mem fun j _ => M.smul_mem _ (reg j))

theorem block_mem (reg : ∀ j, F.x j ∈ M)
    (own : ∀ j k : Miss F, slot T (F.e j) (F.e k) ∈ M) (l : Axis F) : read F l ∈ M := by
  have hh (j k : Miss F) : (∑ a, entry F j k a • read F a) ∈ M := by
    have h := own j k
    rw [slot_second] at h
    simpa only [sub_sub_cancel] using M.sub_mem
      (M.sum_mem (t := Finset.univ) fun a _ => M.smul_mem (T.T (F.e j) (F.e a) (F.e k)) (reg a)) h
  apply (Submodule.Quotient.mk_eq_zero M).mp
  apply (forall_dual_apply_eq_zero_iff ℝ _).mp
  intro p
  let q := p.comp M.mkQ
  have zero : matrix F (fun a => q (read F a)) = 0 := by
    refine Subtype.ext (funext fun j => funext fun k => ?_)
    rw [matrix_apply]
    change (∑ a, entry F j k a * q (read F a)) = 0
    have hq : q (∑ a, entry F j k a • read F a) = 0 := by
      rw [LinearMap.comp_apply,Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero M).mpr (hh j k),map_zero]
    simpa only [map_sum,map_smul,smul_eq_mul] using hq
  change q (read F l) = 0
  rw [← matrix_coord F (fun a => q (read F a)) l,zero,map_zero]

end Ordered

end QINilpotent.PaperI
