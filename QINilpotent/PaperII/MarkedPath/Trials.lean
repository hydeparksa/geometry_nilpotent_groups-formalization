module

public import QINilpotent.PaperII.MarkedPath.Ends

/-! The long end of a symplectic diagram and the two free ends of an orthogonal fork. -/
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

theorem long_trial (v : β ∈ nodes M D) (n : β ∉ J) (e : Bond γ β 2 1) :
    Trial μ α (insert β J) (η+β+η) := by
  have t := s.scale v e
  have u := e.pair s.end_ne
  rw [s.end_length] at u
  norm_num at t u
  apply s.finish (subset_insert _ _) (insert_full s.full β) (s.other v (s.free n))
  · exact u
  · exact fun _ m k => s.away v n m k
  intro δ m k
  obtain rfl := (mem_insert_iff.mp m).resolve_right k
  apply s.new_test v n e
  norm_num
  unfold factor at *
  linarith

theorem fork_trial (v : β ∈ nodes M D) (n : β ∉ J) (e : Bond γ β 1 1)
    (w : δ ∈ nodes M D) (k : δ ∉ J) (h : Bond γ δ 1 1) (o : β (sharp T δ) = 0) :
    Trial μ α (insert δ (insert β J)) (η+(β+δ)+η) := by
  have l := insert_full (insert_full s.full β) δ
  rw [add_assoc] at l
  apply s.finish ((subset_insert _ _).trans (subset_insert _ _)) l
  · rw [map_add,map_add,s.other v (s.free n),s.other w (s.free k),add_zero]
  · rw [LinearMap.add_apply,s.unit_pair e,s.unit_pair h]; ring
  · intro ρ m y
    rw [LinearMap.add_apply,s.away v n m y,s.away w k m y,add_zero]
  intro ρ m y
  rcases m with rfl|u
  · apply s.new_test w k h
    rw [LinearMap.add_apply,o,zero_add,Nat.cast_one,mul_one,← s.same w h]
    unfold factor; linarith
  obtain rfl := (mem_insert_iff.mp u).resolve_right y
  apply s.new_test v n e
  rw [LinearMap.add_apply,sharp_symm δ ρ,o,add_zero,Nat.cast_one,mul_one,← s.same v e]
  unfold factor; linarith

end Stem

end QINilpotent.PaperII.Higher
