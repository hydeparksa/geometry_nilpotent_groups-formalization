module

public import QINilpotent.PaperI.ThresholdCuts.Reflection
public import QINilpotent.PaperI.ThresholdCuts.Modified

/-! The symmetric average commutes with reflection, as do the ordinary and modified projections. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold.Strips.Law
open Cuts Mark Examples.Heis
open scoped RealInnerProductSpace ENNReal
variable {R : ℕ → ℝ} (L : Law R)

theorem J_proj (M : Space L.S) (stable : MapsTo L.J M.W M.W) (u : Hilbert L.μ) :
    M.P (L.J u) = L.J (M.P u) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (stable (M.mem u))
  intro v hv
  rw [← map_sub,L.J_symm,real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).mp (M.rest u) _ (stable hv)

theorem J_inc_x (t : ℝ) (u : Hilbert L.μ) :
    L.J (inc e L.S X u t) = -inc e L.S X (L.J u) (-t) := by
  unfold inc
  rw [← L.J.intervalIntegral_comp_comm ((line_cont L.strong e X u).intervalIntegrable _ _)]
  simp_rw [L.J_X]
  rw [intervalIntegral.integral_comp_neg (fun s => L.S.T (e.exp (s • X)) (L.J u)),neg_zero,
    intervalIntegral.integral_symm]

theorem J_inc_y (t : ℝ) (u : Hilbert L.μ) :
    L.J (inc e L.S Y u t) = inc e L.S Y (L.J u) t := by
  unfold inc
  rw [← L.J.intervalIntegral_comp_comm ((line_cont L.strong e Y u).intervalIntegrable _ _)]
  simp_rw [L.J_Y]

theorem J_mean (i : Fin 3) (r : ℝ) :
    Commute L.J (Frequency.mean L.strong e (L.flag.X i) r) := by
  apply ContinuousLinearMap.ext
  intro u
  change L.J (Frequency.mean L.strong e (L.flag.X i) r u) =
    Frequency.mean L.strong e (L.flag.X i) r (L.J u)
  rw [Frequency.mean_apply,Frequency.mean_apply,map_smul,map_sub]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · have hh (t) (v : Hilbert L.μ) : inc e L.S Z v t = t • v := by
      unfold inc
      have hz : ∀ s : ℝ, L.S.T (e.exp (s • Z)) v = v := L.z_fixed v
      simp only [hz,intervalIntegral.integral_const,sub_zero]
    rw [show L.flag.X 0 = Z by rfl,hh,hh,hh,hh,map_smul,map_smul]
  · rw [show L.flag.X 1 = X by rfl,L.J_inc_x,L.J_inc_x,neg_neg,neg_sub_neg]
  rw [show L.flag.X 2 = Y by rfl,L.J_inc_y,L.J_inc_y]

theorem J_standard (j : ℕ) (u : Hilbert L.μ) :
    (L.standard j).P (L.J u) = L.J ((L.standard j).P u) := by
  rw [standard,Flag.proj,Flag.proj,_root_.map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    L.J_proj _ ((L.flag.band L.strong j i).stable L.J (L.J_mean i _) (L.J_flag i)) u

theorem J_allowed (j : ℕ) : MapsTo L.J (L.allowed j).W (L.allowed j).W := by
  intro u hu
  refine (L.allowed_mem j).mpr fun i hi => (Submodule.mem_orthogonal _ _).mpr ?_
  intro v hv
  obtain ⟨hm,hp⟩ := (L.modes_mem _ _).mp hv
  have hn : L.S.T (e.exp ((-period R i) • X)) v = v := (L.periods v).neg_mem hp
  have hh := L.J_X (-period R i) v
  rw [neg_neg,hn] at hh
  rw [← L.J_symm]
  exact (Submodule.mem_orthogonal _ _).mp (L.exclude hi hu) _
    ((L.modes_mem _ _).mpr ⟨L.J_flag 1 hm,hh.symm⟩)

theorem J_altered (j : ℕ) (u : Hilbert L.μ) :
    (L.altered j).P (L.J u) = L.J ((L.altered j).P u) := by
  rw [L.project,L.project,L.J_proj _ (L.J_allowed _),L.J_standard]

end Threshold.Strips.Law

end QINilpotent.PaperI
