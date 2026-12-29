module

public import QINilpotent.PaperII.ImageFaces.Proper

/-! With both ends of a single bond marked, three reflections give the loss twice the sum of the two roots. -/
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

structure Both (M : Subgroup (V ≃ₗ[ℝ] V)) (Y : T) (μ : T →ₗ[ℝ] ℝ)
    (x : V) (α β : T →ₗ[ℝ] ℝ) : Prop where
  frame : Frame M Y μ x
  left : α ∈ nodes M Y
  right : β ∈ nodes M Y
  bond : Bond α β 1 1
  first : μ (coroot α) = 1
  second : μ (coroot β) = 1

namespace Both
variable (d : Both M Y μ x α β)
include d

theorem subset : ({α,β} : Set _) ⊆ nodes M Y :=
  Set.insert_subset d.left (Set.singleton_subset_iff.mpr d.right)

theorem marked : α ∈ active M Y μ :=
  (d.frame.active_iff d.left.1).mpr (by rw [d.first]; exact zero_lt_one)

theorem bottom : μ-(α+β+(α+β)) ∈ hWeights T := by
  have c := d.frame.toChamber
  have x := mirror_weight c d.left.1 (mirror_weight c d.right.1
    (mirror_weight c d.left.1 d.frame.highest.occurs))
  have b : mirror α (mirror β (mirror α μ)) = μ-(α+β+(α+β)) := by
    simp only [mirror,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      d.first,d.second,coroot_value (ne_of_positive d.left.1),
      d.bond.left,d.bond.right,Nat.cast_one]
    module
  rwa [b] at x

theorem absent : -(α+β+(α+β)) ∉ adjointWeights M T := by
  intro b
  have t := Path.mirror_root d.frame.toChamber d.left.1 b
  have r : mirror α (-(α+β+(α+β))) = -(β+β) := by
    simp only [mirror,LinearMap.add_apply,LinearMap.neg_apply,
      coroot_value (ne_of_positive d.left.1),d.bond.left,Nat.cast_one]
    module
  rw [r] at t
  exact d.frame.reduced d.right t

end Both

end QINilpotent.PaperII.Images
