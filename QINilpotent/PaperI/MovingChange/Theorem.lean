module

public import QINilpotent.PaperI.MovingChange.Agreement
public import QINilpotent.PaperI.AuditMoving.Theorem

/-! Paper I §18, th:moving. The prescribed limiting probability may
come from any regular smoothing at bounded distance. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure Hull
open scoped NNReal

universe u w
variable {G H : Type*} [Group G] [MetricSpace G] [Group H] [MetricSpace H]
    {L : Type u} {M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
    {Ω : Type u} [TopologicalSpace Ω] {T : Motion G Ω}
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    {c m : ℕ} {C : CentralFiltration e c} {D : CentralFiltration d m}
    {P : Split C} {Q : Split D}

variable [IsIsometricSMul G G] [IsIsometricSMul H H]
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [CompactSpace Ω] [SecondCountableTopology Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : ProbabilityMeasure Ω}
    (Φ : Identification P Q) (u : Subdivision G) (v : Subdivision H)

namespace Samples

variable (A : Family e d (unitBall G) (unitBall H)) (π : Ω ≃ₜ A.carrier)

noncomputable def chosen : Samples (A.motion π) e d where
  map z := (π z).val
  cont := A.evaluation π
  based := A.based π
  cocycle z g h := by
    rw [A.rebase π]
    exact (mul_inv_cancel_left _ _).symm
  metric := ⟨_,_,fun z => metric_of_word u v (A.qi _ (π z).property)⟩
  jet := A.jet π
  at_zero z x := A.line_derivative π x z
  jet_cont := A.jet_cont π

end Samples

variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    {σ : Measure K} [IsProbabilityMeasure σ] [CompactSpace K] (a : T.Resolution μ σ)

variable {R : ℕ → ℝ} {F U : ℕ → G → H} {A E J : ℝ} {ξ : ℕ → Ω}
    [MeasurableSpace L] [BorelSpace L] {η : Measure L} [IsAddHaarMeasure η]
    {φ : L → ℝ} {s : ℕ → ℕ}
open scoped ContDiff
include u v

/-- Given any limiting law for the smoothed maps, agreement on the common
kernel yields a full lift. No relation between the two sample spaces or
between their ergodic decompositions is required. -/
theorem moving_smoothing (FR : Estimates.Heat.Input.{0,w})
    (hr : Tendsto R atTop atTop) (qi : ∀ i, QuasiIsometry A E (F i))
    (lim : PointwiseLimit Φ R F) (sm : ContDiff ℝ ∞ φ) (co : HasCompactSupport φ)
    (nn : 0 ≤ φ) (mass : (∫ y, φ y ∂η) = 1) (S : Samples T e d)
    (close : ∀ i g, dist (F i g) (U i g) ≤ J) (left : ∀ i, S.map (ξ i) = rebased (U i) 1)
    (hs : Tendsto s atTop atTop) (law : ScaledLimit T η φ P (R ∘ s) (ξ ∘ s) μ)
    (agree : S.Agrees P Q a) : Lifts Φ := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace H := d.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨B,V,D',b,_,mem,cone,_⟩ := smooth_origins Φ u v hr qi lim
  obtain ⟨Y,tY,coY,sep,cnt,⟨π⟩⟩ := Family.model.{u,_,_,_,_} B
  let _ := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  let ζ (i : ℕ) := π.symm ⟨rebased (V i) 1,mem i⟩
  have eq (i : ℕ) : (π (ζ i)).val = rebased (V i) 1 := by simp [ζ]
  obtain ⟨j,ν,hj,pos,q,inv⟩ :=
    density_limit sm co mass (hr.comp hs) P (B.motion π) (ζ ∘ s) nn
  obtain ⟨K',tK,sepK,cK,cntK,mK,bK,σ',hσ,⟨r⟩⟩ := (B.motion π).decompose inv
  have h := hs.comp hj.tendsto_atTop
  have p : ScaledLimit T η φ P (R ∘ (s ∘ j)) (ξ ∘ (s ∘ j)) μ :=
    fun f => (law f).comp hj.tendsto_atTop
  have near (i : ℕ) (g : G) :
      dist (U ((s ∘ j) i) g) (V ((s ∘ j) i) g) ≤ J + D' :=
    (dist_triangle _ (F _ g) _).trans (add_le_add
      ((dist_comm _ _).le.trans (close _ _)) (b _ _))
  apply (moving_density Φ B π sm co mass r FR (u.compact 1) (unit_nhds G)
    (v.compact 1) (unit_nhds H) hr (ξ := ζ) (by simpa only [eq] using cone) h pos q).2
  exact (S.change_iff P Q a (Samples.chosen u v B π) r v sm co nn mass p q
    (U := U ∘ (s ∘ j)) (V := V ∘ (s ∘ j)) near
    (fun i => left _) (fun i => eq _)).mp agree

end QINilpotent.PaperI.Moving
