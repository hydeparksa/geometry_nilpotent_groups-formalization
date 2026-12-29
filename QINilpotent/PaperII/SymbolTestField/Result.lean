module

public import QINilpotent.PaperII.SymbolTestField.Covariance

/-! Elimination for the smoothed pullbacks of a closed form. The values of
the measured columns are specified on all chains and all frames. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
open MeasureTheory Measure NNReal FiniteType
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {J K : ℝ≥0} {F : G → G} {τ : Form L n} {φ : Mollifier e vol} {σ : fullGroup H.horizontal}

omit [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] in
theorem Approx.covariant (H : Stratified e D i c) (φ : Mollifier e vol)
    (b : Limit) (hf : LocallyLipschitz F) (τ : Form L n) :
    Covariant H ((smoothing H φ hf τ).read vol b) := by
  intro σ C
  funext a
  apply LinearMap.ext
  intro ψ
  let u := smoothing H φ hf τ
  change u.read vol b C (a*σ) ψ = u.read vol b (pushChain (lift σ) _ C) a ψ
  rw [read_apply,read_apply]
  congr 1
  funext t
  rw [values,values,LinearMap.comp_apply,LinearMap.comp_apply,observe_apply,observe_apply,
    lift_mul]
  rfl

structure Data (f : Frame H Y μ) (vol : Measure G) (F : G → G)
    (q : ℕ) (τ : Form L (n+1)) where
  proj : Gauge H n
  U : Chain L (n+1) →ₗ[ℝ] Bundle H
  cov : Covariant H U
  γ : Chain L (n+1) →ₗ[ℝ] Bundle H
  normal : Normal f (act H) proj q U γ
  row : ∀ C σ ψ, U C σ ψ = ((∫ x, ψ.val x *
    pushChain (lift σ) _ (proj.P (cut H _ q C)) (τ.compContinuousLinearMap
      (pansu e D F x)) ∂vol : ℝ) : ℂ)

omit [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ V] in
theorem cut_degree (H : Stratified e D i c) (q : ℕ) (C : Chain L n) :
    chainWeight e D q (cut H n q C) := by
  intro r hr b
  change C (project H n q (b.compContinuousLinearMap _)) = r^q • C (project H n q b)
  rw [project_scale H q hr,map_smul]

theorem data_with (P : Gauge H n) (f : Frame H Y μ)
    (vol : Measure G) [IsHaarMeasure vol] (hf : LocallyLipschitz F)
    {τ : Form L (n+1)} (a : τ ∈ cocycles H (n+1) q) :
    ∃ h : Data f vol F q τ, h.proj = P := by
  obtain ⟨φ,_⟩ := Mollifier.small e vol (univ_mem (f := 𝓝 (1 : G)))
  obtain ⟨b⟩ := limit_exists
  let t := Approx.smoothing H φ hf τ
  have m : t.read vol b ∈ (Approx.family vol b f n).fields :=
    ⟨t,Approx.smoothing_closed H φ hf a.1,rfl⟩
  obtain ⟨γ,h⟩ := (Approx.family vol b f n).normalise m P (Approx.low H φ hf b a.2)
  exact ⟨⟨P,_,(Approx.covariant H φ b hf τ).columns P q,γ,h,fun C =>
    Approx.same H φ hf b (P.degree (cut_degree H q C)) a.2⟩,rfl⟩

theorem data (g : Generated (fullGroup H.horizontal) Y μ) (f : Frame H Y μ)
    (vol : Measure G) [IsHaarMeasure vol] (hf : LocallyLipschitz F)
    {τ : Form L (n+1)} (a : τ ∈ cocycles H (n+1) q) :
    Nonempty (Data f vol F q τ) := by
  obtain ⟨P⟩ := projection g.polar (kernel_stable H n)
  obtain ⟨h,_⟩ := data_with P f vol hf a
  exact ⟨h⟩

end SymbolTest

end QINilpotent.PaperII
