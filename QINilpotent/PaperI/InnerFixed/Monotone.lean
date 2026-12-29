module

public import QINilpotent.PaperI.InnerFixed.Induced

/-! Compare the two descending chains one way at a time. Only one fixed-space inclusion is needed. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {α β : L →ₗ[ℝ] Values H (Hilbert μ)}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : LieIdeal ℝ H}
variable [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c) (V : Piece N (second N) U)
    (a : FirstMap e (avg α) N) (b : FirstMap e (avg β) N)
    (R : U →ₗ[ℝ] U)
    (mark : ∀ x, avg β x ∈ N → avg α x ∈ N ∧ R (V.p (avg β x)) = V.p (avg α x))
    (fix : ∀ u ∈ fixedLayer (avg β) V, R u = u)
    (first : residual S β V C b ⊤ ≤ fixedLayer (avg β) V)
    (bound : ∀ J ≤ b.D C, ∀ f : Dual ℝ U, GainOn J (errorSize V f e S α) →
      GainOn J (errorSize V (f.comp R) e S β))

include mark fix first

theorem compare_subgroups (j : ℕ)
    (ih : chain (residual S β V C b) j ≤ chain (residual S α V C a) j) :
    b.DOver V C (chain (residual S β V C b) j) ≤ a.DOver V C (chain (residual S α V C a) j) := by
  intro g hg
  rw [b.mem_over] at hg
  obtain ⟨he,hv⟩ := mark (e.exp.symm g) hg.1
  rw [a.mem_over,← hv]
  refine ⟨he,?_⟩
  cases j with
  | zero => rw [chain_zero]; exact Submodule.mem_top
  | succ j =>
    have hh := (descending (residual_mono (S := S) V C b) (Nat.succ_pos j)) hg.2
    rw [chain_succ,chain_zero] at hh
    rw [fix _ (first hh)]
    exact ih hg.2

include bound in
theorem compare_chain (j : ℕ) :
    chain (residual S β V C b) j ≤ chain (residual S α V C a) j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [chain_succ,chain_succ]
    intro x hx
    have hh := first (residual_mono V C b le_top hx)
    apply mem_remaining.mpr
    intro f hf
    have le := compare_subgroups C V a b R mark fix first j ih
    have he := mem_remaining.mp hx (f.comp R) (bound (b.DOver V C _) (fun g hg => hg.1) f (hf.restrict le))
    rwa [LinearMap.comp_apply,fix _ hh] at he

end QINilpotent.PaperI.Scaling
