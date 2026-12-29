module

public import QINilpotent.PaperII.Degree.Zoom

/-! The signed integral is unchanged by a based rescaling of a
proper map. Under locally uniform convergence it eventually stabilises
for each test, provided the inverse images stay in a compact set. -/
@[expose] public section
namespace QINilpotent.PaperII.Degree
open Module MeasureTheory Measure Filter Topology Set Metric Forms Weak
open scoped ContDiff
open Stratified

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]

include H in
theorem signed_rescale (hf : LocallyLipschitz F)
    (hp : ∀ s : Set G, IsCompact s → IsCompact (F ⁻¹' s))
    (x : G) {r : ℝ} (hr : 0 < r) (η : Kernel e) :
    signedIntegral μ e D (PaperII.rescale D F x r) η = signedIntegral μ e D F η := by
  let P (t : unitInterval) := unzoom e D (F x) r t ∘ F ∘ zoom e D x r t
  have lip (t) : LocallyLipschitz (P t) :=
    (unzoom_lip H _ _ _).comp (hf.comp (zoom_lip e D _ _ _))
  have ct : Continuous (Function.uncurry P) :=
    (unzoom_cont H (F x) r).comp (continuous_fst.prodMk (hf.continuous.comp (zoom_cont H x r)))
  have ub : uniformlyProper (fun _ : unitInterval => F) :=
    fun s hs => ⟨_,hp s hs,fun _ => Subset.rfl⟩
  have pr : uniformlyProper P := (unzoom_proper H (F x) r).comp (ub.comp (zoom_proper H x r))
  have eq0 : P 0 = F := by
    funext y
    simp [P,zoom,unzoom,slide_zero,delta_one H,H.generates.symm zero_lt_one]
  have eq1 : P 1 = PaperII.rescale D F x r := by
    funext y
    simp [P,zoom,unzoom,slide_one,Real.exp_log hr,PaperII.rescale]
  exact eq1 ▸ eq0 ▸ signed_invariant H μ lip ct pr η 1 0

variable {ι : Type*} {l : Filter ι} {P : ι → G → G}

omit [IsIsometricSMul G G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem chart_limit (e : ExpChart G L) (hf : Continuous F)
    (lim : ∀ x, Tendsto (Function.uncurry P) (l ×ˢ 𝓝 x) (𝓝 (F x))) :
    TendstoLocallyUniformly (fun j => inChart e (P j)) (inChart e F) l := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro x
  have a := ((inChart_continuous e hf).tendsto x).comp (tendsto_snd (f := l))
  have b := (e.exp.symm.continuous.tendsto _).comp
    ((lim (e.exp x)).comp ((tendsto_id (x := l)).prodMap (e.exp.continuous.tendsto x)))
  exact (a.prodMk_nhds b).mono_right (nhds_le_uniformity _)

include H in
theorem signed_limit (hf : LocallyLipschitz F) (lip : ∀ᶠ j in l, LocallyLipschitz (P j))
    (lim : ∀ x, Tendsto (Function.uncurry P) (l ×ˢ 𝓝 x) (𝓝 (F x))) (η : Kernel e)
    {K : Set G} (hk : IsCompact K) (sub : F ⁻¹' tsupport η.val ⊆ K)
    (ub : ∀ᶠ j in l, P j ⁻¹' tsupport η.val ⊆ K) :
    ∀ᶠ j in l, signedIntegral μ e D (P j) η = signedIntegral μ e D F η := by
  obtain ⟨χ,hχ⟩ := plateau e hk
  have hp : covers F χ η := fun x hx => hχ x (sub hx)
  obtain ⟨ε,pos,h⟩ := comparison H μ hf hp
  have b := (tendstoLocallyUniformly_iff_forall_isCompact.mp (chart_limit e hf.continuous lim)) _
    ((value_compact χ).fderiv ℝ).isCompact
  filter_upwards [lip,ub,Metric.tendstoUniformlyOn_iff.mp b ε pos] with j hj hu hd
  exact h _ hj (fun x hx => hχ x (hu hx)) (fun x hx => by rw [dist_comm]; exact hd x hx)

end QINilpotent.PaperII.Degree
