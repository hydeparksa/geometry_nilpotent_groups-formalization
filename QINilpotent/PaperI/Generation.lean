module

public import QINilpotent.Common.LieTriple
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Last paragraph of Paper I §17. Mathlib indexes the lower central
series from zero, so its term 1 is the commutator ideal. -/
@[expose] public section
namespace QINilpotent.PaperI
open LieModule Module
variable {H G : Type*} [LieRing H] [LieAlgebra ℝ H] [LieRing G] [LieAlgebra ℝ G]

abbrev layer (H : Type*) [LieRing H] [LieAlgebra ℝ H] (n : ℕ) :=
  lowerCentralSeries ℝ H H n

theorem generate_step (A : LieSubalgebra ℝ H) (n : ℕ)
    (approx : ∀ x : H, x ∈ A.toSubmodule ⊔ (layer H n).toSubmodule) :
    (layer H 1).toSubmodule ≤ A.toSubmodule ⊔ (layer H (n+1)).toSubmodule := by
  unfold layer
  rw [lowerCentralSeries_succ, lowerCentralSeries_zero,
    LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
  rintro _ ⟨x, _, y, _, rfl⟩
  obtain ⟨u, hu, a, ha, rfl⟩ := Submodule.mem_sup.mp (approx x)
  obtain ⟨v, hv, b, hb, rfl⟩ := Submodule.mem_sup.mp (approx y)
  rw [lowerCentralSeries_succ]
  apply Submodule.mem_sup.mpr
  refine ⟨⁅u,v⁆, A.lie_mem hu hv, ⁅u,b⁆ + -⁅v+b,a⁆, ?_, ?_⟩
  · apply Submodule.add_mem
    · exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) hb
    · apply Submodule.neg_mem
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (v+b)) ha
  · rw [lie_skew, ← add_assoc, ← lie_add, ← add_lie]

theorem generate [LieModule.IsNilpotent H H] (A : LieSubalgebra ℝ H)
    (first : ∀ x : H, x ∈ A.toSubmodule ⊔ (layer H 1).toSubmodule) :
    ∀ x : H, x ∈ A := by
  have aux (n : ℕ) : ∀ x : H, x ∈ A.toSubmodule ⊔ (layer H n).toSubmodule := by
    induction n with
    | zero => simp [layer, lowerCentralSeries_zero]
    | succ n ih =>
      intro x
      exact (sup_le le_sup_left (generate_step A n ih)) (first x)
  obtain ⟨n, hn⟩ := IsNilpotent.nilpotent ℝ H H
  intro x
  obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp (aux n x)
  change y ∈ lowerCentralSeries ℝ H H n at hy
  rw [hn, LieSubmodule.mem_bot] at hy
  rw [hy, add_zero]
  exact hu

theorem marked_bijective [LieModule.IsNilpotent H H]
    [FiniteDimensional ℝ G] [FiniteDimensional ℝ H] (B : G →ₗ⁅ℝ⁆ H)
    (dims : finrank ℝ G = finrank ℝ H)
    (first : ∀ y : H, ∃ x : G, y - B x ∈ layer H 1) :
    Function.Bijective B := by
  have onto : Function.Surjective B := by
    apply generate B.range
    intro y
    obtain ⟨x, hx⟩ := first y
    exact Submodule.mem_sup.mpr ⟨B x, ⟨x,rfl⟩, y - B x, hx, add_sub_cancel _ _⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := B.toLinearMap) dims).mpr onto, onto⟩

end QINilpotent.PaperI
