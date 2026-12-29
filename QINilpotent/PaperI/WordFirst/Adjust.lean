module

public import QINilpotent.PaperI.WordFirst.Slow

/-! The hypotheses on the two first paths for a realised gauge. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open Cuts PaperII Detection Mark Scaling Filter Topology MeasureTheory PaperII.Weak
open scoped NNReal ENNReal Pointwise

universe u
variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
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
variable {U Y : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Y] [Module ℝ Y]
    (p₀ : M →ₗ[ℝ] Y) (hz : ∀ x y, p₀ (d.ad x y) = 0)
variable (p : U →ₗ[ℝ] Y) {E C : Submodule ℝ U}
    (r : F.Acts S) (strong : S.Strong) (X : Split Q)
    {z : Values M (Hilbert μ)} (hz' : PolyMoments μ (rep z))
    (v : (r.change X hz'.all).Velocity a θ)

include Q P hu r strong v hz

theorem actual_first :
    let _ := ExpChart.lieRing Q.smooth
    let _ := ExpChart.lieAlgebra Q.smooth
    ∀ (I : LieIdeal ℝ M), Cocycle.Concentrated I.toSubmodule θ →
    ∀ (b : FirstMap a (avg θ) I) (W : Piece I (second I) U),
      (∀ g, u g ∈ b.DOver W P E) →
      (∀ x ∈ I, p (W.p x) = p₀ x) →
      ModGain (b.DOver W P E) (fun l => errorSize W l a S θ) E →
      ∃ ε : ℝ, FirstData W (cuts H (origins F u)) (wordLog H (r.change X hz'.all) u)
        E ε p (fun w ω => p₀ (wordLog H F u w ω)) := by
  let _ := ExpChart.lieRing Q.smooth
  let _ := ExpChart.lieAlgebra Q.smooth
  intro _ _ I h b W k co gain
  obtain ⟨ε,he,hs,gh⟩ := actual_gain H Q P hu v (r.change_acts X hz'.all) strong I h b W k gain
  refine ⟨ε,he,hs,gh,?_⟩
  have hi := log_inner Q (u := u) v (N := I.toSubmodule) (fun _ _ hw => I.lie_mem hw) h
    (fun g => (k g).1)
  apply ((gauge_endpoints H Q p₀ hz hz' u F).raise (by linarith : 0 ≤ 1-ε)).congr
  intro w
  filter_upwards [hi (wordPoint H w)] with ω hw
  exact congrArg (p₀ (wordLog H F u w ω) - ·) (co _ hw).symm

end QINilpotent.PaperI.Geometry
