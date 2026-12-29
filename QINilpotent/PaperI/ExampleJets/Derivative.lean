module

public import QINilpotent.PaperI.ExampleJets.Cauchy

/-! Differentiating a limit in raw coordinates and returning to the left frame. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open scoped ContDiff
open Paths
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → H → E} {u : H → E}

noncomputable def ordinary (v : H → V →L[ℝ] E) (x : V) :=
  (v (H.coord.symm x)).comp (transport (-x.1.2))

theorem Field.ordinary (h : Field u) (x : V) :
    HasFDerivAt (u ∘ H.coord.symm) (ordinary (D u) x) x := by
  refine ((ContDiff.differentiable h (by simp) _).hasFDerivAt).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  have he : transport x.1.2 (transport (-x.1.2) v) = v := by
    simpa only [neg_neg] using transport_inv (-x.1.2) v
  change _ = fderiv ℝ _ x (transport x.1.2 (transport (-x.1.2) v))
  rw [he]

theorem derivative_limit {p : ℕ → V → E} {q : V → E} {a : ℕ → V → V →L[ℝ] E}
    {b : V → V →L[ℝ] E}
    (hd : ∀ i x, HasFDerivAt (p i) (a i x) x) (hp : ∀ x, Tendsto (fun i => p i x) atTop (𝓝 (q x)))
    (hb : Continuous b)
    (hj : ∀ x, Tendsto (fun w : ℕ × V => a w.1 w.2) (atTop ×ˢ 𝓝 x) (𝓝 (b x))) (x : V) :
    HasFDerivAt q (b x) x := by
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (f := p) (f' := a) ?_
    (Eventually.of_forall fun w => hd _ _) (Eventually.of_forall hp)
  rw [tendstoUniformlyOnFilter_iff_tendsto]
  exact ((hb.continuousAt.tendsto.comp tendsto_snd).prodMk_nhds (hj x)).mono_right
    (nhds_le_uniformity _)

theorem Regular.deriv (h : Regular f) (t : TendstoUniformly f u atTop) {v : H → V →L[ℝ] E}
    (d : TendstoUniformly (fun i => D (f i)) v atTop) (x : V) :
    HasFDerivAt (u ∘ H.coord.symm) (ordinary v x) x := by
  have hc : Continuous (fun w : (V →L[ℝ] E) × V => w.1.comp (transport (-w.2.1.2))) :=
    continuous_fst.clm_comp (smooth_transport.continuous.comp continuous_snd.fst.snd.neg)
  refine derivative_limit (a := fun i => ordinary (D (f i)))
    (fun i => (h.field i).ordinary) (fun y => t.tendsto_at _) ?_ ?_ x
  · exact hc.comp (((h.diff.continuous d).comp H.chart.symm.continuous).prodMk continuous_id)
  intro y
  have hy : Tendsto (fun w : ℕ × V => H.coord.symm w.2) (atTop ×ˢ 𝓝 y) (𝓝 (H.coord.symm y)) :=
    (H.chart.symm.continuous.tendsto _).comp tendsto_snd
  exact hc.continuousAt.tendsto.comp ((h.diff.joint d tendsto_fst hy).prodMk_nhds tendsto_snd)

theorem Regular.D_limit (h : Regular f) (t : TendstoUniformly f u atTop) {v : H → V →L[ℝ] E}
    (d : TendstoUniformly (fun i => D (f i)) v atTop) : D u = v := by
  funext g
  apply ContinuousLinearMap.ext
  intro x
  rw [D,(h.deriv t d _).fderiv]
  change v g (transport (-g.y) (transport g.y x)) = _
  rw [transport_inv]


end QINilpotent.PaperI.Examples.Heis
