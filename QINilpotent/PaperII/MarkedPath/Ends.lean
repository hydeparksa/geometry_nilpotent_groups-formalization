module

public import QINilpotent.PaperII.MarkedPath.Reflections

/-! The common comparison for the three possible endings of a simple path. -/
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
    {ι κ : Type*}
    {ρ ψ τ ζ : T →ₗ[ℝ] ℝ} {a b₀ p q : ℕ}
namespace Stem
variable (s : Stem M D μ α J γ η)
include s

theorem finish (h : J ⊆ I) (k : Wall.Full I (η+ξ))
    (p : μ (sharp T ξ) = 0) (v : ξ (sharp T γ) = -(2 * factor α))
    (z : ∀ δ ∈ J, δ ≠ γ → ξ (sharp T δ) = 0)
    (w : ∀ δ ∈ I, δ ∉ J → 2 * μ (sharp T δ) ≤ (η+ξ+η) (sharp T δ)) :
    Trial μ α I (η+ξ+η) where
  full := k.add (AddSubmonoid.closure_mono h s.full.mem)
  cost := by simp only [map_add,s.price,p]; ring
  test δ m := by
    by_cases b : δ ∈ J
    · rw [LinearMap.add_apply,LinearMap.add_apply]
      by_cases t : δ = γ
      · subst δ; rw [s.last,v]; linarith
      rw [s.rest _ b t,z _ b t]
      linarith
    exact w δ m b

theorem new_test (v : β ∈ nodes M D) (n : β ∉ J) (e : Bond γ β a b)
    (z : 2 * (a:ℝ) * factor α ≤ ξ (sharp T β)) :
    2 * μ (sharp T β) ≤ (η+ξ+η) (sharp T β) := by
  rw [LinearMap.add_apply,LinearMap.add_apply,s.other v (s.free n),sharp_symm η β,
    s.inner_tip v n e]
  linarith

theorem away (v : β ∈ nodes M D) (n : β ∉ J) {δ} (m : δ ∈ J) (k : δ ≠ γ) :
    β (sharp T δ) = 0 := by
  rw [sharp_symm,s.closed_off _ m k _ v n]

theorem short_trial (v : β ∈ nodes M D) (n : β ∉ J) (e : Bond γ β 1 2) :
    Trial μ α (insert β J) (η+(β+β)+η) := by
  have t := s.scale v e
  have u := e.pair s.end_ne
  rw [s.end_length] at u
  norm_num at t u
  have l := (insert_full s.full β).add (AddSubmonoid.subset_closure (mem_insert β J))
  rw [add_assoc] at l
  apply s.finish (subset_insert _ _) l
  · rw [map_add,map_add,s.other v (s.free n),add_zero]
  · rw [LinearMap.add_apply,u]; ring
  · intro δ m k; rw [LinearMap.add_apply,s.away v n m k,add_zero]
  intro δ m k
  obtain rfl := (mem_insert_iff.mp m).resolve_right k
  apply s.new_test v n e
  rw [LinearMap.add_apply]
  norm_num
  unfold factor at *
  linarith

end Stem

end QINilpotent.PaperII.Higher
