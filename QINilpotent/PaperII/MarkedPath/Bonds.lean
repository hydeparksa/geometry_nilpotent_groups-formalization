module

public import QINilpotent.PaperII.MarkedPath.Marks

/-! All possibilities for a single edge of the undirected graph, with both Cartan integers. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}
    {ι κ : Type*} {j l k₀ : ι}
    {ρ ψ τ ζ : T →ₗ[ℝ] ℝ} {a b₀ p q : ℕ}

structure Bond (α β : T →ₗ[ℝ] ℝ) (a b : ℕ) : Prop where
  left : β (coroot α) = -(a:ℝ)
  right : α (coroot β) = -(b:ℝ)

namespace Bond
variable (h : Bond α β a b)
include h

theorem flip : Bond β α b a := ⟨h.right,h.left⟩

theorem pair (u : α ≠ 0) : β (sharp T α) = -(a:ℝ) * factor α := by rw [evaluate u,h.left]

theorem ratio (u : α ≠ 0) (v : β ≠ 0) :
    (a:ℝ) * factor α = (b:ℝ) * factor β := by
  have t := sharp_symm α β
  rw [h.flip.pair v,h.pair u] at t
  linarith

omit h in
theorem equal (h : Bond α β 1 1) (u : α ≠ 0) (v : β ≠ 0) : factor α = factor β := by
  simpa using h.ratio u v

theorem negative (p : 0 < a) (u : α ≠ 0) : β (sharp T α) < 0 := by
  rw [h.pair u]
  exact mul_neg_of_neg_of_pos (by exact neg_lt_zero.mpr (by exact_mod_cast p))
    (factor_pos u)

end Bond

theorem bonds (c : Chamber M D) (u : α ∈ nodes M D) (v : β ∈ nodes M D)
    (h : β (sharp T α) < 0) :
    Bond α β 1 1 ∨ Bond α β 1 2 ∨ Bond α β 2 1 ∨ Bond α β 1 3 ∨ Bond α β 3 1 := by
  obtain ⟨a,p,pa⟩ := integer c u.1 v.1 h
  obtain ⟨b,q,pb⟩ := integer c v.1 u.1 (by rwa [sharp_symm])
  have t := strict v.1 u.1 h
  rw [p,q] at t
  have m : a*b < 4 := by exact_mod_cast t
  have l : a < 4 := lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left a pb) m
  have s : b < 4 := lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right b pa) m
  have e : Bond α β a b := ⟨neg_eq_iff_eq_neg.mp p,neg_eq_iff_eq_neg.mp q⟩
  interval_cases a <;> interval_cases b <;> norm_num at m <;> tauto

end QINilpotent.PaperII.Higher
