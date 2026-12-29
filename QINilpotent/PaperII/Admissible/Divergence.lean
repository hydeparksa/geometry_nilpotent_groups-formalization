module

public import QINilpotent.PaperII.Admissible.Pairing
public import QINilpotent.PaperII.Cofactor.Conclusion

/-! The divergence identity for a locally bounded field extends
from smooth tests to compactly supported locally Lipschitz tests. -/
@[expose] public section
namespace QINilpotent.PaperII.Admissible
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}

theorem test (H : Stratified e D i c) (h : LocalField μ Y) (z : divFree μ e i Y)
    (hf : LocallyLipschitz f) (hs : HasCompactSupport f) :
    (∫ x, diff e i f x (Y x) ∂μ) = 0 := by
  obtain ⟨k,hk⟩ := Leaf.compact_lip_at 1 (compact_ball_one D) hf hs
  obtain ⟨s,p,cp,t,u,sm,hp,l⟩ := regular H μ hk hs
  have lim : Tendsto (fun n => ∫ x, diff e i (p n) x (Y x) ∂μ) atTop
      (𝓝 (∫ x, diff e i f x (Y x) ∂μ)) := by
    simp_rw [(pairing H h hf cp t).2,
      fun n => (pairing H h (hp n).locallyLipschitz cp (u n)).2]
    exact tendsto_finsetSum _ fun j _ => slope_limit H hp hk l (component h j) cp _
  have law : smoothLaw e := H.smooth
  apply tendsto_nhds_unique lim
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  let ψ : Kernel e := ⟨p n,sm n,cp.of_isClosed_subset (isClosed_tsupport _) (u n),subset_univ _⟩
  simp_rw [diff_smooth law i (sm n)]
  exact (z ψ).symm

theorem test_on (H : Stratified e D i c) (h : LocalField μ Y) (ms : MeasurableSet s)
    (z : divFree μ e i (s.indicator Y)) (hf : LocallyLipschitz f) (hs : HasCompactSupport f) :
    (∫ x in s, diff e i f x (Y x) ∂μ) = 0 := by
  have p : LocalField μ (s.indicator Y) := by
    refine ⟨h.measurable.indicator ms,fun K hk => ?_⟩
    obtain ⟨B,hB⟩ := h.bound K hk
    exact ⟨B,fun x hx => (norm_indicator_le_norm_self _ _).trans (hB x hx)⟩
  rw [← integral_indicator ms]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (test H p z hf hs)
  by_cases a : x ∈ s <;> simp [a]

end QINilpotent.PaperII.Admissible
