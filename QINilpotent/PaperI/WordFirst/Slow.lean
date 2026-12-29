module

public import QINilpotent.PaperI.WordFirst.Forms

/-! The first and slow bounds on all words from the corresponding power on the marked subgroup. -/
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
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    (v : F.Velocity a θ) (r : F.Acts S) (strong : S.Strong) {E C : Submodule ℝ U}
variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (q : M →ₗ[ℝ] Z)

include Q P hu v r strong

theorem slow_path (hc : OnCompacts μ F.b) :
    let _ := ExpChart.lieRing Q.smooth
    let _ := ExpChart.lieAlgebra Q.smooth
    ∀ (I : LieIdeal ℝ M), Cocycle.Concentrated I.toSubmodule θ →
    ∀ (b : FirstMap a (avg θ) I) (W : Piece I (second I) U),
      (∀ g, u g ∈ b.DOver W P E) → E ≤ C → Fast W q C →
      ModPower (b.DOver W P E) (fun l => errorSize W l a S θ) C (7/10) →
      SlowPath W q C (cuts H (origins F u)) (wordLog H F u) := by
  let _ := ExpChart.lieRing Q.smooth
  let _ := ExpChart.lieAlgebra Q.smooth
  intro _ _ I h b W k le hf pow
  have t := actual_power H Q P hu v r strong (by norm_num : (0:ℝ) ≤ 7/10) I h b W k le pow
  exact ⟨actual_path H Q P hu v hc I h b W (fun g => (k g).1),hf,t.linear W.s⟩

theorem actual_gain :
    let _ := ExpChart.lieRing Q.smooth
    let _ := ExpChart.lieAlgebra Q.smooth
    ∀ (I : LieIdeal ℝ M), Cocycle.Concentrated I.toSubmodule θ →
    ∀ (b : FirstMap a (avg θ) I) (W : Piece I (second I) U),
      (∀ g, u g ∈ b.DOver W P E) →
      ModGain (b.DOver W P E) (fun l => errorSize W l a S θ) E →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/5 ∧ Growth μ wordCost (1-ε)
        (fun w ω => outside E (W.p (wordLog H F u w ω))) := by
  let _ := ExpChart.lieRing Q.smooth
  let _ := ExpChart.lieAlgebra Q.smooth
  rintro _ _ I h b W k ⟨α,ha,ha',pow⟩
  have t := actual_power H Q P hu v r strong ha I h b W k le_rfl pow
  refine ⟨min (1-α) (1/5),lt_min (by linarith) (by norm_num),min_le_right _ _,t.raise ?_⟩
  linarith [min_le_left (1-α) (1/5)]

end QINilpotent.PaperI.Geometry
