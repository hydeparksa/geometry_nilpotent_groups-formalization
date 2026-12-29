module

public import QINilpotent.PaperI.BoxDiagonal.Limit

/-! The limiting block is the projection of an actual block diagonal automorphism preserving the common kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) {H} (U : Substitution H)
variable (Q : Set G) {κ σ d C K R : ℝ} {m n j : ℕ}
variable {f M U Q}
namespace Record
variable (z : ∀ n : ℕ, Record f M U Q κ σ C n)

variable [Fintype ι] [IsIsometricSMul G G] {l : Ultrafilter ℕ}
    (hl : (l : Filter ℕ) ≤ atTop) (models : M.models f H K)
include hl models

omit hl models [IsIsometricSMul G G] in
theorem on_basis {I : Type*} {p : Filter I} {g : I → V →ₗ[ℝ] V} {A : V →ₗ[ℝ] V}
    (b : Basis ι ℝ V) (h : ∀ j, Tendsto (fun n => g n (b j)) p (𝓝 (A (b j))))
    {v : I → V} {x : V} (hv : Tendsto v p (𝓝 x)) :
    Tendsto (fun n => g n (v n)) p (𝓝 (A x)) := by
  have he (T : V →ₗ[ℝ] V) (y : V) : T y = ∑ j, b.coord j y • T (b j) := by
    conv => lhs; rw [← b.sum_repr y,map_sum]
    simp only [map_smul]
    rfl
  simp only [he (g _) (v _),he A x]
  exact tendsto_finsetSum _ fun j _ =>
    (((b.coord j).continuous_of_finiteDimensional.tendsto x).comp hv).smul (h j)

theorem block_limit :
    ∃ B, BlockIso f B ∧ ∀ {v : ℕ → V} {x : V}, Tendsto v (l : Filter ℕ) (𝓝 x) →
      Tendsto (fun n => (z n).A (v n)) (l : Filter ℕ) (𝓝 (clean f (B x))) := by
  choose A h k using column_limit z hl models
  obtain ⟨B,hB,eB⟩ := stack_iso f A h
  refine ⟨B,hB,?_⟩
  intro v x hv
  refine on_basis (A := (clean f).comp B.toLinearMap) f.e (fun j => ?_) hv
  rw [LinearMap.comp_apply,eB,stack_on f _ (f.in_layer rfl)]
  exact k _ _ rfl

end Record

end QINilpotent.PaperI.Geometry
