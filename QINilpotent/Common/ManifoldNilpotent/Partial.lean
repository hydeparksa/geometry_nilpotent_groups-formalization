module

public import QINilpotent.Common.ManifoldNilpotent.Chart

/-! The two partial differentials of the local product. Symmetry of its second differential exchanges the mixed terms. -/
@[expose] public section
namespace QINilpotent.SmoothExp.Origin
open Module Filter Topology VectorField Set Metric
open scoped ContDiff Manifold

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    (o : Origin E G)

noncomputable def Lfield (x : E) :=
  (fderiv ℝ o.prod (x,0)).comp (ContinuousLinearMap.inr ℝ E E)

noncomputable def Rfield (x : E) :=
  (fderiv ℝ o.prod (0,x)).comp (ContinuousLinearMap.inl ℝ E E)

theorem left_unit (v : E) : o.Lfield 0 v = v := (o.prod_deriv 0 v).trans (zero_add _)

theorem local_prod : ∀ᶠ z in 𝓝 (0:E × E), DifferentiableAt ℝ o.prod z := by
  filter_upwards [(o.smooth_prod.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)]
    with _ h using h.differentiableAt (by simp)

theorem Lfield_has : ∀ᶠ x in 𝓝 (0:E), HasFDerivAt
    (fun z => o.coord (o.point x * o.point z)) (o.Lfield x) 0 := by
  let T := ContinuousLinearMap.inl ℝ E E
  have t : Tendsto T (𝓝 0) (𝓝 0) := (map_zero T) ▸ T.continuous.tendsto 0
  filter_upwards [t.eventually o.local_prod] with x p
  have q : HasFDerivAt (fun z : E => (x,z)) (ContinuousLinearMap.inr ℝ E E) 0 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact p.hasFDerivAt.comp 0 q

theorem Rfield_has : ∀ᶠ x in 𝓝 (0:E), HasFDerivAt
    (fun z => o.coord (o.point z * o.point x)) (o.Rfield x) 0 := by
  let T := ContinuousLinearMap.inr ℝ E E
  have t : Tendsto T (𝓝 0) (𝓝 0) := (map_zero T) ▸ T.continuous.tendsto 0
  filter_upwards [t.eventually o.local_prod] with x p
  have q : HasFDerivAt (fun z : E => (z,x)) (ContinuousLinearMap.inl ℝ E E) 0 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  exact p.hasFDerivAt.comp 0 q

theorem second : DifferentiableAt ℝ (fderiv ℝ o.prod) 0 :=
  (o.smooth_prod.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)

theorem Lfield_smooth : DifferentiableAt ℝ o.Lfield 0 := by
  let T := ContinuousLinearMap.inl ℝ E E
  have d : DifferentiableAt ℝ (fderiv ℝ o.prod) (T 0) := by rw [map_zero]; exact o.second
  exact (d.comp 0 T.differentiableAt).clm_comp (differentiableAt_const _)

theorem partial_deriv (T : E →L[ℝ] E × E) (v : E × E) (x : E) :
    fderiv ℝ (fun y => fderiv ℝ o.prod (T y) v) 0 x =
    fderiv ℝ (fderiv ℝ o.prod) 0 (T x) v := by
  have d : DifferentiableAt ℝ (fderiv ℝ o.prod) (T 0) := by rw [map_zero]; exact o.second
  have q := (d.hasFDerivAt.comp 0 T.hasFDerivAt).clm_apply (hasFDerivAt_const v _)
  simpa [Function.comp_def] using DFunLike.congr_fun q.fderiv x

theorem mixed (u v : E) :
    fderiv ℝ (fun x => o.Rfield x v) 0 u = fderiv ℝ (fun x => o.Lfield x u) 0 v := by
  exact (o.partial_deriv (ContinuousLinearMap.inr ℝ E E) (v,0) u).trans
    (((o.smooth_prod.isSymmSndFDerivAt (by simp)).eq (0,u) (v,0)).trans
      (o.partial_deriv (ContinuousLinearMap.inl ℝ E E) (0,u) v).symm)

end QINilpotent.SmoothExp.Origin
