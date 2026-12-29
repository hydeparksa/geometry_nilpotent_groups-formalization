module

public import QINilpotent.PaperI.WordFirst.Log

/-! The power estimate is read in the actual first logarithm, since its marking lies in the prescribed subspace. -/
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

include v r Q P strong hu

theorem actual_power {α : ℝ} (ha : 0 ≤ α) :
    let _ := ExpChart.lieRing Q.smooth
    let _ := ExpChart.lieAlgebra Q.smooth
    ∀ (I : LieIdeal ℝ M), Cocycle.Concentrated I.toSubmodule θ →
    ∀ (b : FirstMap a (avg θ) I) (W : Piece I (second I) U),
      (∀ g, u g ∈ b.DOver W P E) → E ≤ C →
      ModPower (b.DOver W P E) (fun l => errorSize W l a S θ) C α →
      Growth μ wordCost α (fun w ω => outside C (W.p (wordLog H F u w ω))) := by
  let _ := ExpChart.lieRing Q.smooth
  let _ := ExpChart.lieAlgebra Q.smooth
  intro _ _ I h b W k le power l
  let l' := l.comp (outside C)
  have zero : ∀ z ∈ C, l' z = 0 := fun _ hz => by
    rw [LinearMap.comp_apply,outside_kill hz,map_zero]
  have kill : ∀ z ∈ derived d I.toSubmodule, (l'.comp W.p) z = 0 := by
    rw [derived_eq Q I]
    exact fun _ hz => (congrArg l' (W.kill _ hz)).trans (map_zero _)
  have hi : d.ideal I.toSubmodule := fun _ _ hz => I.lie_mem hz
  apply pull_on H hu ha k (fun w => (F.moments _).linear (l'.comp W.p)) (power l' ((Submodule.mem_dualAnnihilator _).mpr zero))
  intro w p hp ht
  let g := u (wordPoint H w)
  have hg := k (wordPoint H w)
  have he := v.inner_ae Q r strong hi (l'.comp W.p) kill h g hg.1
  have hz : (l'.comp W.p) (mean μ (θ (a.exp.symm g))) = 0 := zero _ (le hg.2)
  simp only [map_sub,hz,sub_zero] at he
  exact (lp_ae p he).ge

end QINilpotent.PaperI.Geometry
