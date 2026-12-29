module

public import QINilpotent.PaperI.Ambiguity.Ordinary

/-! Every regular row obeys the single power one third on ambient flows. -/
@[expose] public section
namespace QINilpotent.PaperI.Ambiguity
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak Mark Scaling
open scoped RealInnerProductSpace ENNReal Pointwise
open OneThird


universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {Y : L} {α β : L →ₗ[ℝ] Hilbert μ} {a b : ℝ}
variable (T : Spatial S) (strong : S.Strong) [IsProbabilityMeasure μ]
include strong T

theorem power (w : Windows e S α) (Y : L) :
    RayPower e (fun g p => size p (Scalar.integral e S α g)) Y (1/3) := by
  obtain ⟨_,_,win⟩ := w Y
  obtain ⟨A,hA,h⟩ := ray_of_window (α := α) T strong win 2 (by norm_num)
  obtain ⟨K,hK,k⟩ := hA.cost
  refine ⟨K,hK,fun r hr t ht p hp he => ?_⟩
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near hr (by norm_num : (1:ℝ) < 2)
  have ht' : |t| ≤ 2 * radius n := by rw [radius_eq,← pow_succ']; exact ht.trans hi.le
  have le : A n p ≤ K p := by
    have pos : 0 < p.toReal := by linarith [two hp he]
    apply (Real.rpow_le_rpow_iff (hA.nonneg n p) (hK.nonneg p) pos).mp
    simpa using k p hp he {n}
  have bound := Real.rpow_le_rpow (by positivity) lo (show 0 ≤ (1:ℝ)/3 by norm_num)
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_one_div] at bound
  exact (h n t ht' p hp he).trans ((mul_le_mul bound le (hA.nonneg _ _)
    (by positivity)).trans_eq (mul_comm _ _))

end QINilpotent.PaperI.Ambiguity
