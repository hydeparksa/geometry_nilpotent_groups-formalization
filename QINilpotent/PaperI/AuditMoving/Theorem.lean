module

public import QINilpotent.PaperI.AuditMoving.Hull

/-! Paper I §18, th:moving. The prescribed smooth weight on the source need not be symmetric. Even the choice of a moving origin does not require any measurability of the original quasi-isometries. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open PaperII Scaling Geometry Metric
open scoped NNReal

open Hull

universe u w
variable {G H : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G]
    [Group H] [MetricSpace H] [IsIsometricSMul H H]
    {L : Type u} {M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    {c m : ℕ} {C : CentralFiltration e c} {D : CentralFiltration d m}
    {P : Split C} {Q : Split D} (Φ : Identification P Q)
    (u : Subdivision G) (v : Subdivision H) {A E : ℝ} {F : ℕ → G → H}
open scoped ContDiff

include u v

theorem moving_metric_law {R : ℕ → ℝ} (hr : Tendsto R atTop atTop)
    (qi : ∀ n, QuasiIsometry A E (F n)) (lim : PointwiseLimit Φ R F)
    [MeasurableSpace L] [BorelSpace L] {η : Measure L} [Measure.IsAddHaarMeasure η]
    {φ : L → ℝ} (sm : ContDiff ℝ ∞ φ) (co : HasCompactSupport φ)
    (nn : 0 ≤ φ) (mass : (∫ y, φ y ∂η) = 1) (FR : Estimates.Heat.Input.{0,w}) :
    ∃ (T : Family e d (unitBall G) (unitBall H)) (U : ℕ → G → H) (J : ℝ),
      (∀ n x, dist (F n x) (U n x) ≤ J) ∧ (∀ n, SmoothSample e d (U n)) ∧
      T.carrier = closure {f | ∃ n g, f = rebased (U n) g} ∧
      UniformFrames e d (fun f : T.carrier => f.val) ∧
      (∃ (K D : ℝ), ∀ f ∈ T.carrier, QuasiIsometry K D f) ∧
    ∃ (Ω : Type u) (_ : TopologicalSpace Ω) (_ : T2Space Ω) (_ : CompactSpace Ω)
      (_ : SecondCountableTopology Ω) (_ : MeasurableSpace Ω) (_ : BorelSpace Ω)
      (π : Ω ≃ₜ T.carrier) (ξ : ℕ → Ω) (s : ℕ → ℕ) (μ : ProbabilityMeasure Ω),
      (∀ n, (π (ξ n)).val = rebased (U n) 1) ∧ StrictMono s ∧
      ScaledLimit (T.motion π) η φ P (R ∘ s) (ξ ∘ s) μ ∧ (T.motion π).Invariant μ ∧
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : T2Space K) (_ : CompactSpace K)
      (_ : SecondCountableTopology K) (_ : MeasurableSpace K) (_ : BorelSpace K)
      (σ : Measure K) (_ : IsProbabilityMeasure σ) (a : (T.motion π).Resolution μ σ),
      LiftsModulo Φ ∧ (Agrees T π a P Q → Lifts Φ) := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace H := d.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨T,U,J,b,t,mem,cone,k,h,a⟩ := smooth_origins Φ u v hr qi lim
  obtain ⟨Ω,tΩ,coΩ,sep,cnt,⟨π⟩⟩ := Family.model.{u,_,_,_,_} T
  let _ := borel Ω
  have : BorelSpace Ω := ⟨rfl⟩
  let ξ (n : ℕ) := π.symm ⟨rebased (U n) 1,mem n⟩
  have eq (n : ℕ) : (π (ξ n)).val = rebased (U n) 1 := by simp [ξ]
  obtain ⟨s,μ,hs,pos,ll,inv⟩ := density_limit sm co mass hr P (T.motion π) ξ nn
  obtain ⟨K,tK,sepK,cK,cntK,mK,bK,σ,hσ,⟨r⟩⟩ := (T.motion π).decompose inv
  refine ⟨T,U,J,b,t,k,h,a,Ω,tΩ,sep,coΩ,cnt,_,this,π,ξ,s,μ,eq,hs,ll,inv,
    K,tK,sepK,cK,cntK,mK,bK,σ,hσ,r,?_⟩
  exact moving_density Φ T π sm co mass r FR (u.compact 1) (unit_nhds G)
    (v.compact 1) (unit_nhds H) hr (by simpa only [eq] using cone)
    hs.tendsto_atTop pos ll

end QINilpotent.PaperI.Moving
