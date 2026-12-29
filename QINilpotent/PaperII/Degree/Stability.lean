module

public import QINilpotent.PaperII.Degree.Homotopy

/-! Local stability of the smooth degree integral around a continuous
map. The only required approximation is uniform closeness on the
compact support of the derivative of the cut-off. -/
@[expose] public section
namespace QINilpotent.PaperII.Degree
open Module MeasureTheory Measure Filter Topology Set Metric Forms Weak
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {n : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    (ν : Measure L) [IsAddHaarMeasure ν]
    {χ : L → ℝ}
    {η : L → ℝ} {f : L → L}

omit [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem away_derivative {x : L} (h : χ =ᶠ[𝓝 x] fun _ => 1) :
    x ∉ tsupport (fderiv ℝ χ) := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  have he : χ =ᶠ[𝓝 y] fun _ => 1 := hy
  change fderiv ℝ χ y = 0
  rw [he.fderiv_eq,fderiv_const_apply]

theorem stable (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hη : ContDiff ℝ ∞ η)
    (hf : Continuous f) (hp : ∀ x, f x ∈ tsupport η → χ =ᶠ[𝓝 x] fun _ => 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g h : L → L, ContDiff ℝ ∞ g → ContDiff ℝ ∞ h →
      (∀ x ∈ tsupport (fderiv ℝ χ), dist (g x) (f x) < ε) →
      (∀ x ∈ tsupport (fderiv ℝ χ), dist (h x) (f x) < ε) →
      chartIntegral ν χ η g = chartIntegral ν χ η h := by
  let K := tsupport (fderiv ℝ χ)
  have hc' : IsCompact (f '' K) := (hc.fderiv ℝ).isCompact.image hf
  have sep : f '' K ⊆ (tsupport η)ᶜ := by
    rintro _ ⟨x,hx,rfl⟩ h
    exact away_derivative (hp x h) hx
  obtain ⟨ε,pos,hε⟩ := hc'.exists_cthickening_subset_open (isClosed_tsupport _).isOpen_compl sep
  refine ⟨ε,pos,fun g h hg hh bg bh => ?_⟩
  let F : ℝ × L → L := fun p => (1-p.1) • g p.2 + p.1 • h p.2
  have sm : ContDiff ℝ ∞ F :=
    ((contDiff_const.sub contDiff_fst).smul (hg.comp contDiff_snd)).add
      (contDiff_fst.smul (hh.comp contDiff_snd))
  have kill (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : L) (hx : fderiv ℝ χ x ≠ 0) :
      η (F (t,x)) = 0 := by
    have hk : x ∈ K := subset_tsupport _ hx
    have b : F (t,x) ∈ ball (f x) ε := convex_ball (f x) ε
      (mem_ball.mpr (bg x hk)) (mem_ball.mpr (bh x hk))
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    exact image_eq_zero_of_notMem_tsupport (hε (mem_cthickening_of_dist_le _ (f x) _ _
      (mem_image_of_mem f hk) (mem_ball.mp b).le))
  simpa [F] using smooth_homotopy ν hχ hc hη sm kill

end QINilpotent.PaperII.Degree
