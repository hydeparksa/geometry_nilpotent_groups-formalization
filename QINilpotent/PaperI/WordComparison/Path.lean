module

public import QINilpotent.PaperI.WordComparison.Levels

/-! Paper I §7, le:path for the gauged cocycle on the stable subgroup. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open Cuts PaperII Detection Mark Scaling Filter Topology MeasureTheory PaperII.Weak
open scoped NNReal ENNReal Pointwise

universe u
variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {c : ℕ}
    [FiniteDimensional ℝ L]
variable {Ω T : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A R M : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {d : ExpChart R M} {m : ℕ} (Q : CentralFiltration d m)
    {a : ExpChart A T} {n : ℕ} (P : CentralFiltration a n)
    {F : Cocycle μ A d} {S : Action A (Hilbert μ)}
    {θ : T →ₗ[ℝ] Values M (Hilbert μ)}
    {u : G →* A} (hu : Continuous u)
variable {U W Z : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
    (X : Split Q) (q : M →ₗ[ℝ] Z)
    (r : F.Acts S) {z : Values M (Hilbert μ)} (hz : PolyMoments μ (rep z))
    (h : (r.change X hz.all).Marked a S θ)
    (mom : ∀ t, PolyMoments μ (rep (θ t)))
    (hc : OnCompacts μ F.b) (one : ∀ ω, F.b 1 ω = 0)

include hu h mom hc one

set_option maxHeartbeats 1400000 in
theorem le_path :
    let _ := ExpChart.lieRing Q.smooth
    let _ := ExpChart.lieAlgebra Q.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (R₂ : Piece (second I) (third I) W)
      (hn : Attains I θ),
      let b := h.firstMap Q P I hn
      let E := stable (residual S θ V P b)
      let p := (X.project 0).comp V.s
      let j := (Image E p).subtype
      (∀ g, u g ∈ b.DOver V P E) →
      Eligible V (b.DOver V P E) (fun l => errorSize V l a S θ) E q →
      ∀ {i : Image E p →ₗ[ℝ] L} (H : Stratified e D i c)
        (π : X.Layer 0 →ₗ[ℝ] Image E p), (∀ y : Image E p, π y.val = y) →
        (∀ ω, LipschitzWith K (original F u (X.project 0) π ω)) →
      ∀ (q₂ : L →ₗ[ℝ] X.Layer 1) (q₃ : L →ₗ[ℝ] Z),
        (∀ x y, q₂ (e.ad (i x) (i y)) = X.twoBracket x.val y.val) →
        (∀ x y z, q₃ (H.tensor.T x y z) = (induced (tensor V q) E p).T x y z) →
        ∃ ε : ℝ, PathEstimates H (X.project 0) j π q₂ q₃ F (r.change X hz.all) u
          (π.comp (p.comp V.p))
          ((projectPair E p (pairing V R₂ q) ((X.project 1).comp R₂.s)).comp (read₂ V R₂))
          q ε := by
  let _ := ExpChart.lieRing Q.smooth
  let _ := ExpChart.lieAlgebra Q.smooth
  intro _ _ I V R₂ hn b E p j k el i H π pr lip q₂ q₃ b₂ b₃
  have br := h.co_beta Q P mom X I V R₂ hn
  obtain ⟨co₁,co₂⟩ := ordinary_layers Q X I V R₂
  have read := Eligible.reads V R₂ _ _ el
  obtain ⟨C,le,fast,power⟩ := el
  exact word_comparison Q P hu (X.project 0) X.ordinary.kill p r h.strong X hz h.velocity H π pr
    X.twoBracket q₂ q₃ ((X.project 1).comp R₂.s) q b₂ one lip hc I
    ((Cocycle.concentrated_iff Q I).mpr hn) b V R₂ k co₁ co₂ b₃ read br.invisible
    (stable_gain Q P h mom I V hn) le fast power

end QINilpotent.PaperI.Geometry
