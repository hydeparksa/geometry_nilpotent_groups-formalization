module

public import QINilpotent.PaperII.ImagePair.Peak

/-! In type A₂ reflection of any possible successor gives the difference of the simple roots. -/
@[expose] public section
namespace QINilpotent.PaperII.Images
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Higher

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
variable {a : ℕ} {m n₀ : ℝ}

namespace Pair

theorem stop_single (c : Chamber M Y) (u : α ∈ nodes M Y) (v : β ∈ nodes M Y)
    (n : α ≠ β) (e : Bond α β 1 1) : -(α+(α+β)) ∉ adjointWeights M T := by
  intro m
  have t := Path.mirror_root c u.1 m
  have f : mirror α (-(α+(α+β))) = α - β := by
    rw [mirror,LinearMap.neg_apply,LinearMap.add_apply,LinearMap.add_apply,
      coroot_value (ne_of_positive u.1),e.left,Nat.cast_one]
    module
  rw [f] at t
  obtain ⟨X,x,h⟩ := mem_adjointWeights.mp t
  exact h (no_difference c u v n x)

theorem a_two (p : Pair M Y μ x α β 1 1 1) : p.HighestRoot (α + β) := by
  refine ⟨?_,?_,?_,?_,?_,stop_single p.toChamber p.left p.right p.diff p.bond,?_⟩
  · have t := Path.mirror_root p.toChamber p.left.1 p.right.1.2
    have e : mirror α (-β) = -(α+β) := by
      rw [mirror,LinearMap.neg_apply,p.bond.left,Nat.cast_one]
      module
    rwa [e] at t
  · rw [LinearMap.add_apply]
    exact lt_add_of_pos_right _ p.right.1.1
  · rw [LinearMap.add_apply]
    exact lt_add_of_pos_left _ p.left.1.1
  · rw [LinearMap.add_apply,coroot_value p.nz,p.bond.left]
    norm_num
  · rw [LinearMap.add_apply,coroot_value p.nz',p.bond.right]
    norm_num
  rw [add_comm α β]
  exact stop_single p.toChamber p.right p.left p.diff.symm p.bond.flip

end Pair

end QINilpotent.PaperII.Images
