module

public import QINilpotent.PaperII.MarkedPath.Forced

/-! The short end of a double edge cannot also have two simple neighbours. The indicated sum would have non-positive square. -/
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

theorem twice (α : T →ₗ[ℝ] ℝ) : α (sharp T α) = 2 * factor α := by unfold factor; ring

theorem positive_square (h : 0 < ξ D) : 0 < ξ (sharp T ξ) :=
  sharp_pos (fun e => h.ne' (by rw [e]; rfl))

theorem double_branch (c : Chamber M D) (u : γ ∈ nodes M D) (v : β ∈ nodes M D)
    (w : δ ∈ nodes M D) (z : ρ ∈ nodes M D) (e : Bond γ β 2 1)
    (d : Bond γ δ 1 1) (t : Bond γ ρ 1 1) (n : β ≠ δ) (k : β ≠ ρ)
    (l : δ ≠ ρ) : False := by
  let ξ := γ+γ+β+δ+ρ
  have g := ne_of_positive u.1
  have p := positive_square (show 0 < ξ D from add_pos (add_pos (add_pos
    (add_pos u.1.1 u.1.1) v.1.1) w.1.1) z.1.1)
  have f := e.ratio g (ne_of_positive v.1)
  have a := e.pair g
  have b := d.pair g
  have r := t.pair g
  norm_num at f a b r
  simp only [ξ,map_add,LinearMap.add_apply,twice,sharp_symm γ β,sharp_symm γ δ,sharp_symm γ ρ,
    sharp_symm δ β,sharp_symm ρ β,sharp_symm ρ δ,
    ← f,← d.equal g (ne_of_positive w.1),← t.equal g (ne_of_positive z.1),a,b,r] at p
  linarith [nonpos c v w n,nonpos c v z k,nonpos c w z l]

end QINilpotent.PaperII.Higher
