module

public import QINilpotent.PaperII.DoublePath.Branch

/-! A double edge with an extension at its long end has at most two short vertices on the path from the mark. -/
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
variable (v₀ : β ∈ nodes M D) (n₀ : β ∉ J) (e₀ : Bond γ β 2 1)
include v₀ n₀ e₀

theorem long_square (w : δ ∈ nodes M D) (k : δ ∉ insert β J) (h : Bond β δ 1 1)
    (t : γ ≠ α) (l : ρ ∈ J) (p : Bond γ ρ 1 1) (r : ρ ≠ α) : False := by
  let ξ := η+ρ+γ+γ+β+β+δ
  have g := ne_of_positive v₀.1
  have q := ne_of_positive w.1
  have a := s.end_node.1.1
  have u := s.subset l
  have z := positive_square (show 0 < ξ D from add_pos (add_pos (add_pos
    (add_pos (add_pos (add_pos s.root.1 u.1.1) a) a) v₀.1.1) v₀.1.1) w.1.1)
  have f := s.scale v₀ e₀
  have m := s.inner_tip v₀ n₀ e₀
  have b := e₀.pair s.end_ne
  rw [s.end_length] at b
  have d := h.pair g
  norm_num at f m b d
  have j := (distinct s.end_node.1 (p.negative one_pos s.end_ne)).symm
  have kn : δ ∉ J := fun y => k (.inr y)
  have y := nonpos s.toChamber s.end_node w (fun e => kn (e ▸ s.tip))
  have o := s.other s.end_node t
  have b' := s.other u r
  simp only [ξ,map_add,LinearMap.add_apply,twice,
    sharp_symm ρ η,sharp_symm γ η,sharp_symm η β,sharp_symm δ η,
    sharp_symm γ ρ,sharp_symm β ρ,sharp_symm δ ρ,sharp_symm γ β,
    sharp_symm δ γ,sharp_symm β δ,
    s.length,s.end_length,s.same u p,← h.equal g q,← f,
    s.rest _ l j,b',s.last,o,s.contact _ w kn,s.unit_pair p,
    s.closed_off _ l j _ v₀ n₀,s.closed_off _ l j _ w kn,m,b,d] at z
  linarith

theorem before_long (w : δ ∈ nodes M D) (k : δ ∉ insert β J) (h : Bond β δ 1 1)
    (t : γ ≠ α) : J = {α,γ} ∧ Bond γ α 1 1 := by
  obtain ⟨ρ,l,p,v⟩ := s.back t
  have e : ρ = α := by
    by_contra r
    exact s.long_square v₀ n₀ e₀ w k h t l p r
  exact ⟨v e,e ▸ p⟩

end Stem

end QINilpotent.PaperII.Higher
