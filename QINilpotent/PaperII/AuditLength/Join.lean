module

public import QINilpotent.PaperII.AuditLength.Compose

/-! Concatenation of two horizontal arcs. We stop the first arc and add
the displacement along the second. This proves absolute continuity at
the junction even for unbounded controls. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Length
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L}

variable {f g : ℝ → L} {s r b : ℝ}

omit [NormedSpace ℝ L] in
theorem concatenate (a : AbsolutelyContinuousOnInterval f 0 s)
    (d : AbsolutelyContinuousOnInterval g 0 r) (u : 0 ≤ s) (v : 0 ≤ r) (m : f s = g 0) :
    AbsolutelyContinuousOnInterval (fun t => if t ≤ s then f t else g (t-s)) 0 (s+r) := by
  have p : AbsolutelyContinuousOnInterval (fun t => f (min t s)) 0 (s+r) := by
    refine change_time a (.inl (monotone_id.min monotone_const)) ?_ ?_
    · exact fun x y => by simpa using (LipschitzWith.id.min_const s).dist_le_mul x y
    rw [uIcc_of_le u,uIcc_of_le (add_nonneg u v)]
    exact fun _ h => ⟨le_min h.1 u,min_le_right _ _⟩
  have q : AbsolutelyContinuousOnInterval (fun t => g (max (t-s) 0)) 0 (s+r) := by
    have j : LipschitzWith 1 (fun t : ℝ => t-s) :=
      LipschitzWith.of_dist_le_mul fun x y => by simp [Real.dist_eq]
    refine change_time d (.inl (by intro x y h; dsimp; gcongr)) ?_ ?_
    · exact fun x y => by simpa using (j.max_const 0).dist_le_mul x y
    rw [uIcc_of_le v,uIcc_of_le (add_nonneg u v)]
    exact fun _ h => ⟨le_max_right _ _,max_le (by linarith [h.2]) v⟩
  have c := (LipschitzWith.const (g 0)).lipschitzOnWith.absolutelyContinuousOnInterval
    (a := 0) (b := s+r)
  refine ((p.add q).sub c).congr ?_
  intro x _
  by_cases h : x ≤ s
  · simp [h]
  · have l := le_of_not_ge h
    simp [min_eq_right l,max_eq_left (sub_nonneg.mpr l),m,h,add_comm]

theorem except_cut (s : ℝ) : ∀ᵐ t : ℝ, t ≠ s :=
  measure_eq_zero_iff_ae_notMem.mp (measure_singleton s)

omit [IsTopologicalGroup G] in
theorem join {x y z : G} {p q : ℝ}
    (h : p ∈ costs e i x y) (k : q ∈ costs e i y z) : p + q ∈ costs e i x z := by
  obtain ⟨s,f,v,a,rfl⟩ := h
  obtain ⟨r,g,w,d,rfl⟩ := k
  let P (t : ℝ) := if t ≤ s then f t else g (t-s)
  let u (t : ℝ) := if t ≤ s then v t else w (t-s)
  have st := a.duration
  have rt := d.duration
  have cut := e.exp.injective (a.finish.trans d.start.symm)
  have le : s ≤ s+r := by linarith
  have first : EqOn (fun t => ‖v t‖) (fun t => ‖u t‖) (uIoc 0 s) := by
    rw [uIoc_of_le st]
    exact fun _ ht => by simp [u,ht.2]
  have last : EqOn (fun t => ‖w (t-s)‖) (fun t => ‖u t‖) (uIoc s (s+r)) := by
    rw [uIoc_of_le le]
    exact fun _ ht => by simp [u,not_le_of_gt ht.1]
  have l := IntervalIntegrable.congr first a.speed
  have j := IntervalIntegrable.congr last (by
    simpa [add_comm] using d.speed.comp_sub_right s)
  refine ⟨s+r,P,u,⟨add_nonneg st rt,concatenate a.ac d.ac st rt cut,l.trans j,?_,?_,?_⟩,?_⟩
  · have fd : ∀ᵐ t : ℝ, t-s ∈ Ioc 0 r →
        HasDerivAt g (e.psi (g (t-s)) (i (w (t-s)))) (t-s) := by
      simpa only [sub_eq_add_neg] using
        (measurePreserving_add_right volume (-s)).quasiMeasurePreserving.ae d.horizontal
    filter_upwards [a.horizontal,fd,except_cut s] with t ht ft ne mem
    rcases ne.lt_or_gt with b|b
    · have eq : P =ᶠ[𝓝 t] f := by
        filter_upwards [gt_mem_nhds b] with z hz using ite_eq_left (le_of_lt hz)
      simpa only [eq.eq_of_nhds,show u t = v t from ite_eq_left b.le] using
        (ht ⟨mem.1,b.le⟩).congr_of_eventuallyEq eq
    · have eq : P =ᶠ[𝓝 t] fun u => g (u-s) := by
        filter_upwards [lt_mem_nhds b] with z hz using ite_eq_right (not_le_of_gt hz)
      have hd := ft ⟨sub_pos.mpr b,by linarith [mem.2]⟩
      rw [eq.eq_of_nhds,show u t = w (t-s) from ite_eq_right (not_le_of_gt b)]
      apply HasDerivAt.congr_of_eventuallyEq _ eq
      simpa [Function.comp_def] using hd.scomp t ((hasDerivAt_id' t).sub_const s)
  · simpa [P,st] using a.start
  · rcases rt.eq_or_lt with h|h
    · subst r
      simpa [P,cut] using d.finish
    simpa [P,not_le_of_gt h] using d.finish
  rw [← intervalIntegral.integral_add_adjacent_intervals l j]
  congr 1
  · exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ ht => first ht)
  · have eq := intervalIntegral.integral_congr_ae
      (a := s) (b := s+r) (μ := volume) (f := fun t => ‖w (t-s)‖) (g := fun t => ‖u t‖)
      (Eventually.of_forall fun _ ht => last ht)
    simpa only [intervalIntegral.integral_comp_sub_right (fun t => ‖w t‖),sub_self,
      add_sub_cancel_left] using eq

end QINilpotent.PaperII.Audit.Length
