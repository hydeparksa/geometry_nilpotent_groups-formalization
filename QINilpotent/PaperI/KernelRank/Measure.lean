module

public import QINilpotent.PaperI.KernelRank.Tensor

/-! Evaluation on a finite basis preserves rank. Thus maximality here is
exactly maximal rank of the first slot of the scalar triple. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Filter Topology


namespace Kernels

variable {U Z : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup Z] [Module ℝ Z] (T : Triple U Z)

theorem pencil_rank (q : Dual ℝ Z) :
    finrank ℝ (pencil T q).range + finrank ℝ (slice T q).first = finrank ℝ U := by
  rw [slice_ker]
  exact (pencil T q).finrank_range_add_finrank_ker

theorem maximal_iff (q : Dual ℝ Z) : Maximal T q ↔
    ∀ r, finrank ℝ (slice T q).first ≤ finrank ℝ (slice T r).first := by
  unfold Maximal Generic
  apply forall_congr'
  intro r
  have mq := pencil_rank T q
  have mr := pencil_rank T r
  omega

theorem maximal_exists : ∃ q, Maximal T q := generic_exists (pencil T)

theorem maximal_nonzero (ne : T.T ≠ 0) {q : Dual ℝ Z} (hq : Maximal T q) : q ≠ 0 := by
  rintro rfl
  have all (r : Dual ℝ Z) : pencil T r = 0 := by
    have le := hq r
    rw [map_zero,LinearMap.range_zero,finrank_bot] at le
    exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero le))
  apply ne
  ext x y z
  apply (forall_dual_apply_eq_zero_iff ℝ _).mp
  intro r
  change (slice T r).T x y z = 0
  apply (slice T r).mem_first.mp _ y z
  rw [slice_ker,all,LinearMap.ker_zero]
  exact Submodule.mem_top

end Kernels

end QINilpotent.PaperI
