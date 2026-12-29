module

public import QINilpotent.Common.Equivariance
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The descending invariant subspaces in Paper II, Proposition red:minimal.
We isolate the consequence of translation comparison on zero-triple leaves.
The displacement space can be taken to be the span of all pF(g) - p(g). -/
@[expose] public section
namespace QINilpotent.PaperII
open Module
variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] (t : Triple V Z)

def invariantUnder (A : Set (V ≃ₗ[ℝ] V)) (E : Submodule ℝ V) : Prop :=
  ∀ g ∈ A, E.map g.toLinearMap = E

theorem proper_comparison (hS : t.first = ⊥) {E : Submodule ℝ V} (hne : E ≠ ⊥) :
    t.comparison E ≠ ⊤ := by
  intro h
  apply hne
  apply bot_unique
  intro z hz
  have hc : z ∈ t.common := by
    apply t.mem_common.mpr
    intro x y
    have hx : x ∈ t.comparison E := h.symm ▸ Submodule.mem_top
    exact hx y z hz
  rw [← hS]
  exact t.common_le_first hc

theorem map_member {g : V ≃ₗ[ℝ] V} {x : V} {K : Submodule ℝ V} :
    g x ∈ K.map g.toLinearMap ↔ x ∈ K := by
  constructor
  · rintro ⟨y, hy, eq⟩
    have e : y = x := g.injective eq
    exact e ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩

theorem invariant_restricted (A : Set (V ≃ₗ[ℝ] V))
    (autos : ∀ g ∈ A, ∃ k : Z ≃ₗ[ℝ] Z, ∀ x y z, t.T (g x) (g y) (g z) = k (t.T x y z))
    {K : Submodule ℝ V} (hK : invariantUnder A K) :
    invariantUnder A (t.restricted K) := by
  intro g hg
  obtain ⟨k, hk⟩ := autos g hg
  ext x
  obtain ⟨x, rfl⟩ := g.surjective x
  have h := t.restricted_iff g k hk K x
  rw [hK g hg] at h
  rw [h]
  exact map_member

theorem invariant_step (A : Set (V ≃ₗ[ℝ] V))
    (autos : ∀ g ∈ A, ∃ k : Z ≃ₗ[ℝ] Z, ∀ x y z, t.T (g x) (g y) (g z) = k (t.T x y z))
    {K : Submodule ℝ V} (hK : invariantUnder A K) :
    invariantUnder A (K ⊓ t.comparison (t.restricted K)) := by
  intro g hg
  obtain ⟨k, hk⟩ := autos g hg
  have hd := invariant_restricted t A autos hK g hg
  ext x
  obtain ⟨x, rfl⟩ := g.surjective x
  have h := t.comparison_iff g k hk (t.restricted K) x
  rw [hd] at h
  have h' : g x ∈ K ↔ x ∈ K := by
    have e : g x ∈ K.map g.toLinearMap ↔ x ∈ K :=
      map_member
    rw [hK g hg] at e
    exact e
  have e : g x ∈ (K ⊓ t.comparison (t.restricted K)).map g.toLinearMap ↔
      x ∈ K ⊓ t.comparison (t.restricted K) :=
    map_member
  rw [e, Submodule.mem_inf, Submodule.mem_inf, h, h']

theorem stable_space [FiniteDimensional ℝ V] (A : Set (V ≃ₗ[ℝ] V))
    (autos : ∀ g ∈ A, ∃ k : Z ≃ₗ[ℝ] Z, ∀ x y z, t.T (g x) (g y) (g z) = k (t.T x y z))
    (U K : Submodule ℝ V) (start : U ≤ K) (inv : invariantUnder A K)
    (shift : ∀ E, invariantUnder A E → t.restricted E = E → U ≤ t.comparison E) :
    ∃ B, U ≤ B ∧ B ≤ K ∧ invariantUnder A B ∧ B ≤ t.comparison (t.restricted B) := by
  classical
  let P (n : ℕ) := ∃ B : Submodule ℝ V,
    U ≤ B ∧ B ≤ K ∧ invariantUnder A B ∧ finrank ℝ B = n
  have ex : ∃ n, P n := ⟨_, K, start, le_rfl, inv, rfl⟩
  obtain ⟨B, hu, hb, hi, he⟩ := Nat.find_spec ex
  refine ⟨B, hu, hb, hi, ?_⟩
  have hd := invariant_restricted t A autos hi
  have hz : t.restricted (t.restricted B) = t.restricted B := by
    apply le_antisymm (fun _ hx => hx.1)
    intro x hx
    exact ⟨hx, fun y hy z h => hx.2 y hy.1 z h.1⟩
  let D := B ⊓ t.comparison (t.restricted B)
  have pd : P (finrank ℝ D) :=
    ⟨D, le_inf hu (shift _ hd hz), inf_le_left.trans hb, invariant_step t A autos hi, rfl⟩
  have eq : D = B := Submodule.eq_of_le_of_finrank_le inf_le_left (he ▸ Nat.find_min' ex pd)
  exact le_trans (le_of_eq eq.symm) inf_le_right

end QINilpotent.PaperII
