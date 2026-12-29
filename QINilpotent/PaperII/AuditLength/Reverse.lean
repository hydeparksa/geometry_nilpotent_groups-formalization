module

public import QINilpotent.PaperII.AuditLength.Join

/-! Reversing time replaces the horizontal velocity by its negative.
The two arcs have equal cost. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Length
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L}

omit [IsTopologicalGroup G] in
theorem reverse {x y : G} {p : ℝ} (h : p ∈ costs e i x y) : p ∈ costs e i y x := by
  obtain ⟨s,f,v,a,rfl⟩ := h
  have u := a.duration
  let g (t : ℝ) := f (s-t)
  let w (t : ℝ) := -v (s-t)
  have c : AbsolutelyContinuousOnInterval g 0 s := by
    refine change_time a.ac (.inr (fun _ _ h => sub_le_sub_left h s)) ?_ ?_
    · intro x y
      simp only [Real.dist_eq]
      rw [show (s-x)-(s-y) = y-x by ring,abs_sub_comm]
    rw [uIcc_of_le u]
    exact fun _ h => ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  have d : IntervalIntegrable (fun t => ‖w t‖) volume 0 s := by
    simpa [w] using (a.speed.comp_sub_left s).symm
  refine ⟨s,g,w,⟨u,c,d,?_,by simpa [g] using a.finish,by simpa [g] using a.start⟩,?_⟩
  · have l := (volume.measurePreserving_sub_left s).quasiMeasurePreserving.ae a.horizontal
    filter_upwards [l,except_cut s] with t ht n h
    have q := ht ⟨sub_pos.mpr (lt_of_le_of_ne h.2 n),sub_le_self _ h.1.le⟩
    simpa [g,w,Function.comp_def] using q.scomp t ((hasDerivAt_id' t).const_sub s)
  simp only [w,norm_neg]
  rw [intervalIntegral.integral_comp_sub_left (fun t => ‖v t‖),sub_self,sub_zero]

omit [IsTopologicalGroup G] in
theorem self_cost (e : ExpChart G L) (i : V →ₗ[ℝ] L) (x : G) : 0 ∈ costs e i x x :=
  ⟨0,fun _ => e.exp.symm x,fun _ => 0,
    ⟨le_rfl,.rfl,by simp,by simp,e.exp.apply_symm_apply x,e.exp.apply_symm_apply x⟩,by simp⟩

omit [IsTopologicalGroup G] in
theorem same (e : ExpChart G L) (i : V →ₗ[ℝ] L) (x y : G) :
    horizontalDist e i x y = horizontalDist e i y x :=
  congrArg sInf (Set.Subset.antisymm (fun _ => reverse) (fun _ => reverse))

end QINilpotent.PaperII.Audit.Length
