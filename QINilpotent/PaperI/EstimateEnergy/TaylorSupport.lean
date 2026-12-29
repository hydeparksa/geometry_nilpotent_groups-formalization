module

public import QINilpotent.PaperI.EstimateEnergy.TaylorKernel

/-! Compact support for the averaged kernel. The two dilations tend to
zero independently. The estimate is uniform over the observation ball
and over all tests supported in the unit ball. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c) (A : GradedScale e)

private theorem tube {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace Y] {p : P} {K : Set X} {U : Set Y} {f : P × X → Y}
    (hc : Continuous f) (hk : IsCompact K) (hu : IsOpen U)
    (base : ∀ x ∈ K, f (p,x) ∈ U) :
    ∀ᶠ q in 𝓝 p, ∀ x ∈ K, f (q,x) ∈ U := by
  have b : {p} ×ˢ K ⊆ f ⁻¹' U := by
    rintro ⟨q,x⟩ ⟨hq,hx⟩
    change q = p at hq
    subst q
    exact base x hx
  obtain ⟨V,W,hV,_,hm,hw,h⟩ := generalized_tube_lemma isCompact_singleton hk
    (hu.preimage hc) b
  filter_upwards [hV.mem_nhds (hm (mem_singleton _))] with q hq x hx
  exact h (show (q,x) ∈ V ×ˢ W from ⟨hq,hw hx⟩)

include C in
private theorem small_products (η : Kernel e) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), ∀ x ∈ closedBall (0 : L) (1/2), ∀ y ∈ closedBall (0 : L) 1,
      ∀ w ∈ tsupport (value η),
        e.product (e.product (-A.act p.1 y,x), -A.act p.2 w) ∈ closedBall (0 : L) 1 := by
  let f (z : (ℝ × ℝ) × L × L × L) :=
    e.product (e.product (-A.act z.1.1 z.2.2.1,z.2.1), -A.act z.1.2 z.2.2.2)
  have hc : Continuous f := C.smooth.continuous.comp
    ((C.smooth.continuous.comp ((A.polynomial.continuous.comp
      (continuous_fst.fst.prodMk continuous_snd.snd.fst)).neg.prodMk
      continuous_snd.fst)).prodMk
      (A.polynomial.continuous.comp (continuous_fst.snd.prodMk continuous_snd.snd.snd)).neg)
  have ck := (isCompact_closedBall (0 : L) (1/2)).prod
    ((isCompact_closedBall (0 : L) 1).prod (value_compact η).isCompact)
  have base : ∀ t ∈ closedBall 0 (1/2) ×ˢ (closedBall 0 1 ×ˢ tsupport (value η)),
      f ((0,0),t) ∈ ball 0 1 := by
    rintro ⟨x,y,w⟩ ⟨hx,_⟩
    have le : x ∈ ball (0 : L) 1 := closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1) hx
    simpa [f,A.zero,ExpChart.product,e.zero] using le
  filter_upwards [tube hc ck isOpen_ball base] with p hp x hx y hy w hw
  exact ball_subset_closedBall (hp (x,y,w) ⟨hx,hy,hw⟩)

variable [MeasurableSpace L] (ν : Measure L) [BorelSpace L] [IsFiniteMeasureOnCompacts ν]

include C in
theorem averaged_smooth (T : L →L[ℝ] L) {K : Kernel e} (hs : Supported (closedBall 0 1) K)
    (g : 𝓢(L,ℝ)) (x : L) : ContDiff ℝ ∞ (averaged ν T K g x) := by
  rw [averaged_eq ν T hs]
  apply smooth_integral ν _ (isCompact_closedBall _ _)
  exact ((value_smooth K).comp contDiff_snd).smul (g.smooth'.comp
    (C.smooth.comp (contDiff_fst.neg.prodMk (C.smooth.comp
      ((T.contDiff.comp contDiff_snd).neg.prodMk contDiff_const)))))

omit [BorelSpace L] [IsFiniteMeasureOnCompacts ν] in
include C in
theorem averaged_support (η : Kernel e) {l : ℕ} (hl : 0 < l) :
    ∀ᶠ r : ℝ in atTop, ∀ hr : 0 < r, ∀ K : Kernel e, Supported (closedBall 0 1) K →
      ∀ x ∈ closedBall (0 : L) (1/2),
        tsupport (averaged ν (A.act (r^l)⁻¹) K (A.push (inv_pos.mpr (pow_pos hr 2))
          (asSchwartz η)) x) ⊆ closedBall 0 1 := by
  have lim : Tendsto (fun r : ℝ => ((r^l)⁻¹,(r^2)⁻¹)) atTop (𝓝 (0,0)) :=
    (tendsto_pow_atTop hl.ne').inv_tendsto_atTop.prodMk_nhds
      (tendsto_pow_atTop (by norm_num : 2 ≠ (0:ℕ))).inv_tendsto_atTop
  filter_upwards [lim.eventually (small_products C A η)] with r small hr K hs x hx
  refine closure_minimal ?_ isClosed_closedBall
  intro z hz
  by_contra out
  apply hz
  rw [averaged_eq ν _ hs]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  let v := A.act (r^l)⁻¹ y
  let w := e.product (-z, e.product (-v,x))
  have hw : A.act (r^2) w ∉ tsupport (value η) := by
    intro mem
    have h := small x hx y hy _ mem
    rw [A.cancel (pow_pos hr 2).ne'] at h
    apply out
    have eq : e.product (e.product (-v,x),-w) = z := by
      apply e.exp.injective
      simp [w,ExpChart.product,exp_neg,mul_assoc]
    exact eq ▸ (show e.product (e.product (-v,x),-w) ∈ closedBall 0 1 from h)
  change value K y • A.push _ (asSchwartz η) w = 0
  rw [A.push_inv (pow_pos hr 2),asSchwartz_apply,image_eq_zero_of_notMem_tsupport hw,mul_zero,smul_zero]

end QINilpotent.PaperI.Estimates.Heat.Energy
