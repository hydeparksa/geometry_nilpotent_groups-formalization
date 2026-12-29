module

public import QINilpotent.PaperI.WordComparison.Statement

/-! The comparison for realised cocycles and an arbitrary compatible system of free readings. -/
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
variable {U Y : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p₀ : M →ₗ[ℝ] Y) (hz : ∀ x y, p₀ (d.ad x y) = 0)
variable (p : U →ₗ[ℝ] Y) {E C : Submodule ℝ U}
    (r : F.Acts S) (strong : S.Strong) (X : Split Q)
    {z : Values M (Hilbert μ)} (hz' : PolyMoments μ (rep z))
    (v : (r.change X hz'.all).Velocity a θ)
variable {i : Image E p →ₗ[ℝ] L} (H : Stratified e D i c)
    (π : Y →ₗ[ℝ] Image E p) (pr : ∀ a : Image E p, π a.val = a)
    {Z B W : Type*} [AddCommGroup Z] [Module ℝ Z] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup W] [Module ℝ W] (γ : Y →ₗ[ℝ] Y →ₗ[ℝ] B)
    (q₂ : L →ₗ[ℝ] B) (q₃ : L →ₗ[ℝ] Z)
    (π₂ : W →ₗ[ℝ] B) (q : M →ₗ[ℝ] Z)
    (eq₂ : ∀ x y, q₂ (e.ad (i x) (i y)) = γ x.val y.val)
    (one : ∀ ω, F.b 1 ω = 0)
    (lip : ∀ ω, LipschitzWith K (original F u p₀ π ω))

include hu hz strong v pr eq₂ one lip

set_option maxHeartbeats 800000 in
theorem word_comparison (hc : OnCompacts μ F.b) :
    let _ := ExpChart.lieRing Q.smooth
    let _ := ExpChart.lieAlgebra Q.smooth
    ∀ (I : LieIdeal ℝ M), Cocycle.Concentrated I.toSubmodule θ →
    ∀ (b : FirstMap a (avg θ) I) (V : Piece I (second I) U)
      (R₂ : Piece (second I) (third I) W),
      (∀ g, u g ∈ b.DOver V P E) →
      (∀ x ∈ I, p (V.p x) = p₀ x) →
      (∀ x y, π₂ (beta V R₂ x y) = γ (p x) (p y)) →
      (∀ x y z, q₃ (H.tensor.T x y z) = (induced (tensor V q) E p).T x y z) →
      Reads (tensor V q) (beta V R₂) (pairing V R₂ q) E →
      Submodule.map₂ (beta V R₂) E (LinearMap.ker p ⊓ E) = ⊥ →
      ModGain (b.DOver V P E) (fun l => errorSize V l a S θ) E →
      E ≤ C → Fast V q C →
      ModPower (b.DOver V P E) (fun l => errorSize V l a S θ) C (7/10) →
      ∃ ε : ℝ, PathEstimates H p₀ (Image E p).subtype π q₂ q₃ F (r.change X hz'.all) u
        (π.comp (p.comp V.p)) ((projectPair E p (pairing V R₂ q) π₂).comp (read₂ V R₂)) q ε := by
  let _ := ExpChart.lieRing Q.smooth
  let _ := ExpChart.lieAlgebra Q.smooth
  intro _ _ I h b V R₂ k co₁ co₂ co₃ read inv gain ec fast pow
  have l := original_path (e := e) Q p₀ hz π one lip
  have s := slow_path H Q P hu v (r.change_acts X hz'.all) strong q
    (hc.adjust X hz') I h b V k ec fast pow
  obtain ⟨ε,d₁⟩ := actual_first H Q P hu p₀ hz p r strong X hz' v I h b V k co₁ gain
  have l₂ := l.pair H q₂ (j := (Image E p).subtype) (γ := γ) eq₂
  have l₃ := l.cubic H q₃ (t := induced (tensor V q) E p) co₃
  obtain ⟨a₁,a₂,a₃,a₄⟩ := d₁.compare R₂ π pr s read inv l₃ co₂ l₂
  exact ⟨ε,d₁.pos,d₁.small,a₁,a₂,a₃,a₄⟩

end QINilpotent.PaperI.Geometry
