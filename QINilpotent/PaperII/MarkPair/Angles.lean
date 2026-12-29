module

public import QINilpotent.PaperII.MarkPair.Adjacency

/-! The integral edge inequality rules out triangles. A symmetry between neighbours forces a single edge. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}

namespace Frame
variable (f : Frame M D μ x)
include f

theorem adjacent_bound (a : α ∈ nodes M D) (b : β ∈ nodes M D)
    (u : α (sharp T β) < 0) : α (coroot β) ≤ -1 := by
  obtain ⟨k,w,n⟩ := integer f.toChamber b.1 a.1 u
  have t : 1 ≤ (k:ℝ) := by exact_mod_cast n
  linarith

theorem two_links (a : α ∈ nodes M D) (b : β ∈ nodes M D) (c : γ ∈ nodes M D)
    (u : β (sharp T α) < 0) (v : γ (sharp T α) < 0) :
    (α+β+γ) (sharp T α) ≤ 0 := by
  have n := ne_of_positive a.1
  rw [evaluate n]
  apply mul_nonpos_of_nonpos_of_nonneg _ (factor_pos n).le
  rw [LinearMap.add_apply,LinearMap.add_apply,coroot_value n]
  linarith [f.adjacent_bound b a u,f.adjacent_bound c a v]

theorem no_triangle (a : α ∈ nodes M D) (b : β ∈ nodes M D) (c : γ ∈ nodes M D)
    (u : β (sharp T α) < 0) (v : γ (sharp T α) < 0) (w : γ (sharp T β) < 0) : False := by
  let ξ := α+β+γ
  have p : 0 < ξ D := add_pos (add_pos a.1.1 b.1.1) c.1.1
  have n : ξ ≠ 0 := fun l => p.ne' (by rw [l]; rfl)
  have z : ξ (sharp T ξ) ≤ 0 := by
    have r := f.two_links b a c (by rwa [sharp_symm]) w
    have s := f.two_links c a b (by rwa [sharp_symm]) (by rwa [sharp_symm])
    rw [add_comm β α] at r
    rw [show γ+α+β = α+β+γ by abel] at s
    rw [show ξ = α+β+γ from rfl,map_add (sharp T),map_add (sharp T),map_add,map_add]
    exact add_nonpos (add_nonpos (f.two_links a b c u v) r) s
  exact (sharp_pos n).not_ge z

theorem shifted_mark (a : α ∈ active M D μ) (k : A ∈ operators (Mstar M D)) :
    (mem_Mstar.mp k).1.twist α ∈ active M D μ := by
  have r := twist_pair (mem_Mstar.mp k).1 μ α
  rw [FaceOrbit.fixes f.toGenerated k] at r
  exact ⟨f.positive_shift k a.1,r.symm ▸ a.2⟩

omit f in
theorem same_length (k : A ∈ operators (Mstar M D))
    (p : (mem_Mstar.mp k).1.twist α = β) : factor α = factor β := by
  have g := twist_pair (mem_Mstar.mp k).1 α α
  rw [p] at g
  rw [factor,factor,g]

end Frame

end QINilpotent.PaperII.Higher
