module

public import QINilpotent.PaperI.Residual.Least

/-! Iteration from the full layer eventually gives the greatest fixed subspace. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G U : Type*} [Group G] [TopologicalSpace G] [AddCommGroup U] [Module ℝ U]
    {D J : Subgroup G} {w z : Dual ℝ U → G → ℝ≥0∞ → ℝ} {a : ℝ} {f : Dual ℝ U}
    {x : U} {B : Submodule ℝ U}

noncomputable def chain (F : Submodule ℝ U → Submodule ℝ U) (n : ℕ) :=
  F^[n] ⊤

noncomputable def stable (F : Submodule ℝ U → Submodule ℝ U) : Submodule ℝ U :=
  ⨅ n, chain F n

variable {F : Submodule ℝ U → Submodule ℝ U} (h : Monotone F)

theorem chain_zero (F : Submodule ℝ U → Submodule ℝ U) : chain F 0 = ⊤ := rfl

theorem chain_succ (F : Submodule ℝ U → Submodule ℝ U) (n : ℕ) :
    chain F (n+1) = F (chain F n) := Function.iterate_succ_apply' _ _ _

theorem stable_le (F : Submodule ℝ U → Submodule ℝ U) (n : ℕ) : stable F ≤ chain F n :=
  iInf_le _ _

include h

theorem descending : Antitone (chain F) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => rw [chain_zero]; exact le_top
  | succ n ih => rw [chain_succ,chain_succ F n]; rw [chain_succ] at ih; exact h ih

theorem le_stable (hB : B ≤ F B) : B ≤ stable F := by
  apply le_iInf
  intro n
  induction n with
  | zero => rw [chain_zero]; exact le_top
  | succ n ih => rw [chain_succ]; exact hB.trans (h ih)

variable [FiniteDimensional ℝ U]

theorem stabilises : ∃ n : ℕ, ∀ j ≥ n, chain F j = stable F := by
  obtain ⟨_,⟨n,rfl⟩,m⟩ := exists_minimal_of_wellFoundedLT (fun M => M ∈ range (chain F))
    ⟨_,0,rfl⟩
  have he : chain F n ≤ F (chain F n) := by
    rw [← chain_succ F n]
    exact m ⟨_,rfl⟩ (descending h (Nat.le_succ _))
  exact ⟨n,fun j hj => le_antisymm ((descending h hj).trans (le_stable h he)) (stable_le F j)⟩

theorem stable_fixed : F (stable F) = stable F := by
  obtain ⟨n,hn⟩ := stabilises h
  have he := hn (n+1) (Nat.le_succ _)
  rwa [chain_succ,hn _ le_rfl] at he

end QINilpotent.PaperI.Scaling
