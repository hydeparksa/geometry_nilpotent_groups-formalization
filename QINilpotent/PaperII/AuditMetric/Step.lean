module

public import QINilpotent.PaperII.AuditMetric.Glue

/-! Append a unit-time horizontal segment to a Lipschitz horizontal curve, increasing its length by the norm of the appended generator. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}

def reach (e : ExpChart G L) (i : V →ₗ[ℝ] L) (x y : G) (s r : ℝ) :=
  ∃ (f : ℝ → L) (v : ℝ → V) (K : ℝ≥0), LipschitzOnWith K f (Icc 0 s) ∧
    Arc e i x y s f v ∧ (∫ t in (0:ℝ)..s, ‖v t‖) ≤ r

omit [IsTopologicalGroup G] in
theorem reach_zero (e : ExpChart G L) (i : V →ₗ[ℝ] L) (x : G) : reach e i x x 0 0 := by
  refine ⟨fun _ => e.exp.symm x,fun _ => 0,0,LipschitzOnWith.of_dist_le_mul (by simp),
    ⟨le_rfl,.rfl,intervalIntegrable_const,?_,e.exp.apply_symm_apply _,e.exp.apply_symm_apply _⟩,by simp⟩
  simp

omit [IsTopologicalGroup G] in
theorem reach.step {x y : G} {s r : ℝ} (h : reach e i x y s r) (law : smoothLaw e)
    (w : V) : reach e i x (y * e.exp (i w)) (s+1) (r+‖w‖) := by
  obtain ⟨f,v,K,k,a,bd⟩ := h
  let g (t : ℝ) := e.exp.symm (y * e.exp ((t-s) • i w))
  let p (t : ℝ) := if t ≤ s then f t else g t
  let u (t : ℝ) := if t ≤ s then v t else w
  have sm : ContDiff ℝ ∞ g := by
    have d : ContDiff ℝ ∞ (fun t : ℝ => (e.exp.symm y,(t-s) • i w)) :=
      contDiff_const.prodMk ((contDiff_id.sub contDiff_const).smul contDiff_const)
    simpa [g,ExpChart.product,Function.comp_def] using ContDiff.comp law d
  obtain ⟨J,d⟩ := sm.contDiffOn.exists_lipschitzOnWith (by simp) (convex_Icc s (s+1)) isCompact_Icc
  have ep : f s = g s := by simp [g,e.zero,← a.finish]
  have st := a.duration
  have l := glue st (lt_add_one _).le k d ep
  have int : IntervalIntegrable (fun t => ‖u t‖) volume 0 s := by
    refine IntervalIntegrable.congr ?_ a.speed
    rw [uIoc_of_le st]
    exact fun _ ht => by simp [u,ht.2]
  have last : EqOn (fun _ => ‖w‖) (fun t => ‖u t‖) (uIoc s (s+1)) := by
    rw [uIoc_of_le (lt_add_one _).le]
    exact fun _ ht => by simp [u,not_le_of_gt ht.1]
  have j := IntervalIntegrable.congr last (intervalIntegrable_const (μ := volume))
  have pos : 0 ≤ s+1 := by linarith
  refine ⟨p,u,_,l,⟨pos,?_,int.trans j,?_,?_,?_⟩,?_⟩
  · rw [← uIcc_of_le pos] at l
    exact l.absolutelyContinuousOnInterval
  · have cut : ∀ᵐ t : ℝ, t ≠ s := by
      have m : ∀ᵐ t : ℝ, t ∉ ({s} : Set ℝ) := measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
      exact m
    filter_upwards [a.horizontal,cut] with t ht ne mem
    rcases ne.lt_or_gt with b|b
    · have eq : p =ᶠ[𝓝 t] f := by
        filter_upwards [gt_mem_nhds b] with z hz using ite_eq_left (le_of_lt hz)
      simpa only [eq.eq_of_nhds,show u t = v t from ite_eq_left b.le] using
        (ht ⟨mem.1,b.le⟩).congr_of_eventuallyEq eq
    · have eq : p =ᶠ[𝓝 t] g := by
        filter_upwards [lt_mem_nhds b] with z hz using ite_eq_right (not_le_of_gt hz)
      have hd : HasDerivAt g (e.psi (g t) (i w)) t := by
        simpa [g,Function.comp_def] using
          (tangent_line law y (i w) (t-s)).scomp t ((hasDerivAt_id' t).sub_const s)
      rw [eq.eq_of_nhds,show u t = w from ite_eq_right (not_le_of_gt b)]
      exact hd.congr_of_eventuallyEq eq
  · simpa [p,st] using a.start
  · simp [p,g,not_le_of_gt (show (0:ℝ) < 1 from zero_lt_one)]
  rw [← intervalIntegral.integral_add_adjacent_intervals int j]
  have eq : (∫ t in (0:ℝ)..s, ‖u t‖) = ∫ t in (0:ℝ)..s, ‖v t‖ := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le st]
    exact Eventually.of_forall fun _ ht => by simp [u,ht.2]
  have eq' : (∫ t in s..s+1, ‖u t‖) = ∫ _ in s..s+1, ‖w‖ :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ ht => (last ht).symm)
  rw [eq,eq',intervalIntegral.integral_const,add_sub_cancel_left,one_smul]
  exact add_le_add_left bd _

end QINilpotent.PaperII.Audit
