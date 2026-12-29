module

public import QINilpotent.PaperI.SmoothOrbit.Physical

/-! Only moments two and four of the dyadic conclusion of the one-third theorem are required. -/
@[expose] public section
namespace QINilpotent.PaperI.Window
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)} {R : FourthAction S}
    {a : L} {u v : Fourth μ}
variable {α : L →ₗ[ℝ] Fourth μ}
variable [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
    (hS : S.Strong) (h : Scalar.Closed S e (lower α))
variable {n : ℕ} {F : Frame e n} (K : F.Kernel)

open scoped Pointwise

def ThirdGrowth (R : FourthAction S) (e : ExpChart G L) (α : L →ₗ[ℝ] Fourth μ) :=
  ∀ B : Set G, IsCompact B →
    ∃ A D : ℕ → ℝ, Summable (fun j => (A j)^2) ∧ Summable (fun j => (D j)^4) ∧
      (∀ j, 0 ≤ A j) ∧ (∀ j, 0 ≤ D j) ∧
      ∀ j : ℕ, ∀ g ∈ B ^ (2^j : ℕ),
        ‖embed (increment R e α g)‖ ≤ (2 : ℝ)^((j:ℝ)/3) * A j ∧
        ‖increment R e α g‖ ≤ (2 : ℝ)^((j:ℝ)/3) * D j

theorem compact_power {B : Set G} (hB : IsCompact B) (d : ℕ) : IsCompact (B^d) := by
  induction d with
  | zero => rw [pow_zero]; exact isCompact_singleton
  | succ d ih => rw [pow_succ]; exact ih.mul hB

omit [FiniteDimensional ℝ L] in
theorem on_samples (ht : ThirdGrowth R e α) :
    ∃ A D : ℕ → ℝ, Summable (fun j => (A j)^2) ∧ Summable (fun j => (D j)^4) ∧
      (∀ j, 0 ≤ A j) ∧ (∀ j, 0 ≤ D j) ∧
      ∀ j : ℕ, ∀ z ∈ tsupport K.φ,
        ‖embed (samples R α F (8^j) z)‖ ≤ (2 : ℝ)^j * A j ∧
        ‖samples R α F (8^j) z‖ ≤ (2 : ℝ)^j * D j := by
  obtain ⟨B,d,hB,bnd⟩ := F.short K.compact
  obtain ⟨A,D,sq,fr,p,q,ba⟩ := ht (B^d) (compact_power hB d)
  have hi : Function.Injective (fun j : ℕ => 3*j) := by intro i j h; dsimp at h; omega
  refine ⟨_,_,sq.comp_injective hi,fr.comp_injective hi,fun j => p _,fun j => q _,?_⟩
  intro j z hz
  have eq : F.sample z (↑(8^j : ℕ)) ∈ (B^d) ^ (2^(3*j) : ℕ) := by
    rw [← pow_mul,pow_mul 2 3 j]
    exact bnd z hz (8^j)
  have hh := ba _ _ eq
  have he : (((3*j : ℕ) : ℝ) / 3) = (j:ℝ) := by push_cast; ring
  rw [he,Real.rpow_natCast] at hh
  push_cast at hh
  exact hh

end QINilpotent.PaperI.Window
