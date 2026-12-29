module

public import QINilpotent.PaperII.Face.Projection

/-! Bound every homology weight by the exposed horizontal
maximum. Equality implies that the projection onto the face fixes
the weight vector, by taking the limit along the renormalised flow. -/
@[expose] public section
namespace QINilpotent.PaperII.Face
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler Stratified Retract Detection Coercivity
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {E F : Submodule ℝ V} {P Q X : V →L[ℝ] V} {B : L →L[ℝ] L}
    {T : Submodule ℝ (V →L[ℝ] V)} {Y Z : T} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}
    {M : Subgroup (V ≃ₗ[ℝ] V)} {α β μ ν : T →ₗ[ℝ] ℝ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {x : cycles e D n j}

theorem scalar_class (p : PolarGroup (fullGroup H.horizontal)) (h : Words e i c σ q)
    (a : 0 < r) (v : classes H q n j) :
    (representation p h n j).act (r • 1) v = r^j • v := by
  obtain ⟨x,rfl⟩ := class_surjective H (h.surjective H) n j v
  obtain ⟨k,hk,d⟩ := scalar_blocks H r a
  have b := extend_realises H hk
  have eq : extend H (operator k) = D.linear e r := d ▸ extend_dilation H a
  rw [← d,← class_equivariant p h b,← map_smul]
  apply congrArg
  apply Subtype.ext
  change pushChain (extend H (operator k)) _ x.val = r^j • x.val
  rw [eq]
  exact ContinuousLinearMap.ext (x.property.2 r a)

theorem weight_limit (p : PolarGroup (fullGroup H.horizontal)) (h : Words e i c σ q)
    (t : Torus (fullGroup H.horizontal) T) (f : Exposes Y r S)
    {w : classes H q n j} (b : w ∈ weight ((representation p h n j).axis T) ν) :
    Tendsto (fun u : ℝ => Real.exp (u * (ν Y - (j:ℝ)*r)) • w) atTop
      (𝓝 ((representation p h n j).act (faceSpace S).starProjection w)) := by
  let ρ := representation p h n j
  have eq (u : ℝ) : ρ.act (flow (Y.val + (-r) • 1) u) w =
      Real.exp (u * (ν Y - (j:ℝ)*r)) • w := by
    have d := t.le Y.property
    rw [flow_shift,← one_mul (flow Y.val u),← smul_mul_assoc,
      ρ.product (scalar_blocks H _ (Real.exp_pos _)) ((closed_full H).line d _),
      ρ.eigen (closed_full H) d (mem_weight_rep.mp b Y),scalar_class p h (Real.exp_pos _),
      smul_smul,← Real.exp_natCast_mul,← Real.exp_add]
    ring_nf
  have q := ((ρ.vector_cont w).tendsto _).comp (f.contract t.toCommuting)
  simpa only [Function.comp_def,eq] using q

theorem weight_bound (p : PolarGroup (fullGroup H.horizontal)) (h : Words e i c σ q)
    (t : Torus (fullGroup H.horizontal) T) (f : Exposes Y r S)
    {w : classes H q n j} (b : w ∈ weight ((representation p h n j).axis T) ν) (hw : w ≠ 0) :
    ν Y ≤ (j:ℝ)*r := by
  by_contra! a
  have z := Real.tendsto_exp_atBot.comp
    (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr a))
  have g := z.smul (weight_limit p h t f b)
  simp only [Function.comp_def,id_eq,smul_smul,← Real.exp_add,← mul_add,sub_add_sub_cancel,
    sub_self,mul_zero,Real.exp_zero,one_smul,zero_smul] at g
  exact hw (tendsto_nhds_unique tendsto_const_nhds g)

theorem strict_bound (p : PolarGroup (fullGroup H.horizontal)) (h : Words e i c σ q)
    (t : Torus (fullGroup H.horizontal) T) (f : Exposes Y r S) (d : finrank ℝ (faceSpace S) ≤ 1)
    {w : classes H q n j} (b : w ∈ weight ((representation p h n j).axis T) ν) (hw : w ≠ 0)
    (hj : 2 ≤ j) : ν Y < (j:ℝ)*r := by
  refine lt_of_le_of_ne (weight_bound p h t f b hw) ?_
  intro e
  have g := weight_limit p h t f b
  rw [projection_zero p h hj (projection_limit f t.toCommuting) d (Submodule.starProjection_apply_mem _) w] at g
  simp only [e,sub_self,mul_zero,Real.exp_zero,one_smul] at g
  exact hw (tendsto_nhds_unique tendsto_const_nhds g)

end QINilpotent.PaperII.Face
