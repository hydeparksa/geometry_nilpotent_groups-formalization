module

public import QINilpotent.PaperII.MarkedPath.Outgoing

/-! The bond of an outside vertex to the path sum is exactly its bond to the final vertex. -/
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

theorem free (n : β ∉ J) : β ≠ α := fun e => n (e.symm ▸ s.start)

theorem final_pair (b₁ : β ∈ nodes M D) (n : β ∉ J) (e : Bond γ β a b) :
    Bond η β a b := by
  constructor
  · apply mul_right_cancel₀ (factor_pos (ne_of_positive s.root)).ne'
    rw [← evaluate (ne_of_positive s.root),sharp_symm,s.contact β b₁ n,sharp_symm,
      e.pair s.end_ne,s.length,s.end_length]
  have p := ne_of_positive b₁.1
  apply mul_right_cancel₀ (factor_pos p).ne'
  rw [← evaluate p,s.contact _ b₁ n,e.flip.pair p]

theorem scale (b₁ : β ∈ nodes M D) (e : Bond γ β a b) :
    (a:ℝ) * factor α = (b:ℝ) * factor β := by
  have t := e.ratio s.end_ne (ne_of_positive b₁.1)
  rwa [s.end_length] at t

theorem inner_tip (b₁ : β ∈ nodes M D) (n : β ∉ J) (e : Bond γ β a b) :
    β (sharp T η) = -(a:ℝ) * factor α := by
  rw [(s.final_pair b₁ n e).pair (ne_of_positive s.root),s.length]

theorem simple_root (b₁ : β ∈ nodes M D) (n : β ∉ J) (e : Bond γ β 1 1) :
    η+β ∈ positive M D := by
  have m := Path.mirror_root s.toChamber b₁.1 s.root.2
  rw [mirror,LinearMap.neg_apply,(s.final_pair b₁ n e).right,neg_neg,Nat.cast_one,one_smul,
    sub_eq_add_neg,← neg_add] at m
  exact ⟨add_pos s.root.1 b₁.1.1,m⟩

theorem unit_pair (e : Bond γ β 1 1) : β (sharp T γ) = -factor α := by
  rw [e.pair s.end_ne,s.end_length,Nat.cast_one,neg_one_mul]

theorem same (b₁ : β ∈ nodes M D) (e : Bond γ β 1 1) : factor β = factor α :=
  (e.equal s.end_ne (ne_of_positive b₁.1)).symm.trans s.end_length

end Stem

end QINilpotent.PaperII.Higher
