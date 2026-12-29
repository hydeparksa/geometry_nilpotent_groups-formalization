module

public import QINilpotent.PaperI.ChoiceLift.Theorem
public import QINilpotent.PaperI.Compatible.Ordinary
public import QINilpotent.PaperI.MaximalJoint.Windows

/-! Paper I, th:allchoices. The full coordinate attached to a chosen splitting carries the least intrinsic marking. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open PaperII Detection Mark Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open OneThird

universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {F : Cocycle μ G d}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D) {c : ℕ} (C : CentralFiltration e c)
    {Z : Change e S d} (h : F.Marked e S Z.θ) (mom : ∀ t, PolyMoments μ (rep (Z.θ t)))
    (reg : UniformFirst e (ordinary F (Q.project 0)))
    {B : Set G} {R : Set H} (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G))
    (cpt : IsCompact R) (r₁ : R ∈ 𝓝 (1 : H)) {K : ℕ}
    (qi : ∀ ω, WordQI B R K (originalMap F ω))
    (hc : OnCompacts μ F.b) (one : ∀ ω, F.b 1 ω = 0)

include Q C h mom reg b₀ b₁ cpt r₁ qi hc one
universe w
variable (FR : Heat.Input.{0,w})
include FR

variable {P : ℕ → Space S} (hP : Common e P)
    (Λ : (ℕ → ℝ) →ₗ[ℝ] ℝ) (correct : ∀ t a, Tendsto t atTop (𝓝 a) → Λ t = a)
include hP correct

set_option maxHeartbeats 800000 in
theorem Cocycle.Marked.specified_lift (s : L →ₗ[ℝ] Chains L)
    (hs : ∀ z, boundary e (s (boundary e z)) = boundary e z)
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {W : Type*} [AddCommGroup W] [Module ℝ W] :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    let _ : LieModule.IsNilpotent M M := nilpotence D
    let _ := ExpChart.lieRing C.smooth
    let _ := ExpChart.lieAlgebra C.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (T : Piece (Mark.second I) (third I) W)
      (_least : F.Least e S I.toSubmodule) (hz : Cocycle.Realising I.toSubmodule Z),
    let mc := (hz.changed D h Q).mc D C
    let hn := (Cocycle.concentrated_iff D I).mp hz.attained
    ∃ B : L ≃ₗ⁅ℝ⁆ M,
      B.toLinearEquiv.toLinearMap = (Choices.full h.stationary C.smooth mc hn V s).value P Λ ∧
        mc.Matches h.stationary C.smooth hn V T hP Λ B.toLinearEquiv.toLinearMap := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  intro _ _ _ _ _ I V T least hz mc hn
  have poly := h.after_moments D C mom (hz.gauge h) (hz.twisted D h)
  have scalar := eta_moments D poly V.p
  obtain ⟨central,win⟩ := windows_of_least Q C h mom reg b₀ b₁ cpt r₁ qi hc one FR
    I V least hz (Piece.standard (Detection.fourth_le I))
  let R := h.acts.spatial.fourthAction h.strong
  have det := detection h.acts.spatial h.strong h.stationary C mc hn
    (fun a l => (scalar a l).all) R central win
  have cycles := mc.cycles_of_growth h.stationary C hn hP R h.strong central det
  exact Choices.full_lift h.stationary C mc hn V T hP Λ s hs h.strong central cycles correct h.dims
    (hz.firstMap D C h I rfl).first

end QINilpotent.PaperI.Scaling
