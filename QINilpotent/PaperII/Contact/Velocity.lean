module

public import QINilpotent.PaperII.Contact.Lines

/-! A Lipschitz curve whose first component has a velocity has a left
velocity. The other layers of the recentered curve vanish to order
at least two. This yields the full contact identity on each line. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified
open Module NNReal MeasureTheory Measure Filter Topology Metric Set
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [LocallyCompactSpace G] [IsIsometricSMul G G]

omit [IsIsometricSMul G G] in
theorem vertical_local {w : ℝ → G} {t : ℝ} (unit : w t = 1)
    (lip : LocallyLipschitz w) (j : ℕ) :
    HasDerivAt (fun s => H.layer (j+1) (e.exp.symm (w s))) 0 t := by
  classical
  obtain ⟨K,U,hU,l⟩ := lip t
  let d (s : ℝ) := if s ∈ U then w s else 1
  have dt : d t = 1 := (ite_eq_left (mem_of_mem_nhds hU)).trans unit
  have bd (s : ℝ) : dist (d s) (d t) ≤ (K : ℝ) * dist s t := by
    by_cases h : s ∈ U
    · simpa only [d,ite_eq_left h,ite_eq_left (mem_of_mem_nhds hU)] using
        l.dist_le_mul s h t (mem_of_mem_nhds hU)
    · rw [dt,show d s = 1 from ite_eq_right h,dist_self]
      positivity
  have der := vertical_derivative (j := j) (D := D) (f := fun g => H.layer (j+1) (e.exp.symm g))
    ((H.layer _).continuous_of_finiteDimensional.comp e.exp.symm.continuous)
    (by rw [← e.zero,e.exp.symm_apply_apply,map_zero])
    (fun r hr g => by rw [log_scale hr,H.layer_scale _ hr]) bd dt
  exact der.congr_of_eventuallyEq (eventually_of_mem hU fun s hs => by simp [d,hs])

variable [FiniteDimensional ℝ V]

theorem lift_velocity {f : ℝ → G} {y : V} {t : ℝ} (lip : LocallyLipschitz f)
    (proj : HasDerivAt (fun s => H.horizontal.p (f s)) y t) :
    e.leftVelocity f (i y) t := by
  let d (s : ℝ) := (f t)⁻¹ * f s
  have l : LocallyLipschitz d := (isometry_mul_left _).lipschitzWith.locallyLipschitz.comp lip
  have hd (j : ℕ) (_ : j ∈ Finset.range c) :
      HasDerivAt (fun s => H.layer j (e.exp.symm (d s))) (H.layer j (i y)) t := by
    cases j with
    | zero =>
      rw [H.layer_eq (mem_first_stratum _ _ y)]
      have eq (s : ℝ) : H.layer 0 (e.exp.symm (d s)) =
          i (H.horizontal.p (f t)⁻¹ + H.horizontal.p (f s)) := by
        rw [← H.horizontal.add,← H.incl_first]
        rfl
      simp only [eq]
      exact i.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (proj.const_add (H.horizontal.p (f t)⁻¹))
    | succ j =>
      rw [H.layer_zero (Nat.zero_ne_add_one _) (mem_first_stratum _ _ y)]
      exact H.vertical_local (inv_mul_cancel _) l j
  simpa only [H.sum_layers] using! HasDerivAt.fun_sum hd

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem line_velocity (e : ExpChart G L) (x : G) (X : L) (t : ℝ) :
    e.leftVelocity (fun s : ℝ => x * e.exp (s • X)) X t := by
  apply ExpChart.leftVelocity.translate
  have eq (s : ℝ) : e.exp.symm ((e.exp (t • X))⁻¹ * e.exp (s • X)) = (-t+s) • X := by
    rw [← e.neg,← neg_smul,← e.line,e.exp.symm_apply_apply]
  simp only [ExpChart.leftVelocity,eq]
  simpa using (((hasDerivAt_id' t).const_add (-t)).smul_const X)

noncomputable def offset (F : G → G) (x : G) :=
  H.horizontal.p (F x) - H.horizontal.p x

omit [LocallyCompactSpace G] [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem offset_layer (F : G → G) (x : G) :
    i (H.offset F x) = H.layer 0 (displacement e F x) := by
  rw [← H.incl_first]
  change i _ = i (H.horizontal.p (x⁻¹ * F x))
  rw [H.horizontal.add,H.horizontal.inv,add_comm,← sub_eq_add_neg]
  rfl

omit [FiniteDimensional ℝ V] in
theorem offset_local {F : G → G} (hf : LocallyLipschitz F) :
    LocallyLipschitz (H.offset F) := by
  obtain ⟨_,l⟩ := H.horizontal.proj_lip
  exact (l.locallyLipschitz.comp hf).sub l.locallyLipschitz

omit [FiniteDimensional ℝ V] [LocallyCompactSpace G] in
include H in
theorem line_local (x : G) (v : V) :
    LocallyLipschitz (fun s : ℝ => x * e.exp (s • i v)) := by
  obtain ⟨_,l⟩ := path_lip H.horizontal x v
  have eq : path H.horizontal x v = fun s : ℝ => x * e.exp (s • i v) := by
    funext s
    change x * e.exp (i (s • v)) = _
    rw [i.map_smul]
  exact eq ▸ l.locallyLipschitz

noncomputable def contactValue (e : ExpChart G L) (X k du : L) := e.ad k X + e.psi k du

theorem contact_at {F : G → G} (hf : LocallyLipschitz F)
    {x : G} {v du : V} {t : ℝ} (hd : HasDerivAt (along e (i v) (H.offset F) x) du t) :
    HasDerivAt (along e (i v) (displacement e F) x)
      (contactValue e (i v) (along e (i v) (displacement e F) x t) (i du)) t := by
  let l := fun s : ℝ => x * e.exp (s • i v)
  have dp : HasDerivAt (fun s => H.horizontal.p (l s)) v t := by
    simp only [l,H.horizontal.add,H.horizontal_exp,map_smul,H.first_incl]
    simpa using (((hasDerivAt_id' t).smul_const v).const_add (H.horizontal.p x))
  have proj : HasDerivAt (fun s => H.horizontal.p (F (l s))) (du+v) t := by
    simpa only [along,offset,l,sub_add_cancel] using! hd.fun_add dp
  have hm := H.lift_velocity (f := F ∘ l) (hf.comp (H.line_local x v)) proj
  have rel := ExpChart.relative_velocity H.smooth (line_velocity e x (i v) t) hm
  rw [map_add,add_sub_cancel_right] at rel
  exact rel

theorem contact_line {F : G → G} (hf : LocallyLipschitz F) (x : G) (v : V) :
    ∀ᵐ t : ℝ, ∃ du, HasDerivAt (along e (i v) (H.offset F) x) du t ∧
      HasDerivAt (along e (i v) (displacement e F) x)
        (contactValue e (i v) (along e (i v) (displacement e F) x t) (i du)) t := by
  have localLip : LocallyLipschitz (along e (i v) (H.offset F) x) :=
    (H.offset_local hf).comp (H.line_local x v)
  exact (line_ae localLip).mono fun _ d => ⟨_,d.hasDerivAt,H.contact_at hf d.hasDerivAt⟩

end QINilpotent.PaperII.Stratified
