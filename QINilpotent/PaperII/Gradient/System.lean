module

public import QINilpotent.PaperII.Gradient.Estimate

/-! A real first-order system in fixed bases. Its complex symbols are
injective exactly when the complexified kernel contains no rank-one
array. We will apply the system to an orthogonal projection. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module MeasureTheory Measure Weak Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff

namespace Projected
open FiniteType OrthogonalAction

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ]
    (A : τ → κ × ι → ℝ)

noncomputable def apply {M : Type*} [AddCommGroup M] [Module ℝ M] (w : κ × ι → M) (b : τ) :=
  ∑ p, A b p • w p

def rankFree : Prop :=
  ∀ ξ : ι → ℂ, ξ ≠ 0 → ∀ u : κ → ℂ,
    apply A (fun p => u p.1 * ξ p.2) = 0 → u = 0

noncomputable def row (b : τ) : Row ι κ :=
  ∑ p : κ × ι, (A b p : ℂ) • term [p.2] p.1

theorem single_degree (b : τ) : (rowWeights (fun _ => 0)).pure 1 (row A b) := by
  classical
  unfold row
  induction (Finset.univ : Finset (κ × ι)) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Weights.pure.zero _ _
  | insert p s hp h =>
    rw [Finset.sum_insert hp]
    exact ((pure_term (fun _ => 0) [p.2] p.1).smul _).add h

theorem graded : homogeneous (fun _ => 0) (range (row A)) := by
  rintro _ ⟨b,rfl⟩
  exact ⟨1,single_degree A b⟩

theorem evaluate_row {M : Type*} [AddCommGroup M] [Module ℝ M] [Module ℂ M]
    [IsScalarTower ℝ ℂ M] (X : ι → End ℂ M) (u : κ → M) (b : τ) :
    evaluate X u (row A b) = apply A (fun p => X p.2 (u p.1)) b := by
  rw [row,_root_.map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [map_smul,evaluate_term]
  change algebraMap ℝ ℂ (A b p) • _ = _
  rw [IsScalarTower.algebraMap_smul]
  rfl

theorem symbols : injectiveSymbols (range (row A)) ↔ rankFree A := by
  have eq (ξ : ι → ℂ) (u : κ → ℂ) (b : τ) :
      symbol ξ u (row A b) = apply A (fun p => u p.1 * ξ p.2) b := by
    rw [symbol,evaluate_row]
    exact Finset.sum_congr rfl fun p _ => congrArg (fun z : ℂ => A b p • z)
      (mul_comm (ξ p.2) (u p.1))
  simp only [injectiveSymbols,rankFree,forall_mem_range,eq,funext_iff,Pi.zero_apply]

theorem identities (h : rankFree A) (c : ℕ) : ∃ m, bound c m (range (row A)) :=
  left_identities _ (graded A) ((symbols A).mpr h)

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    (v : Basis ι ℝ V)

theorem polynomial [MeasurableSpace L] [BorelSpace L] (h : rankFree A)
    (ν : Measure L) [IsAddHaarMeasure ν] :
    ∃ m, ∀ Ω : Set G, IsOpen Ω → IsConnected Ω → ∀ u : κ → Functional e Ω,
      apply A (fun p => horizontal (stratifiedLaw H) Ω i (v p.2) (u p.1)) = 0 →
      ∀ a, ∃ p, Poly m p ∧ Represents ν (u a) p := by
  obtain ⟨m,hm⟩ := identities A h c
  refine ⟨m,fun Ω ho hc u sol a => polynomial_horizontal H ν ho hc ?_⟩
  apply killed.of_basis v
  have step := (central_horizontal (stratifiedLaw H) H.triangular Ω i).reindex v
  intro w hw
  refine hm.vanish step ?_ w hw.ge a
  rintro _ ⟨b,rfl⟩
  exact (evaluate_row A _ u b).trans (congrFun sol b)

end Projected
end QINilpotent.PaperII
