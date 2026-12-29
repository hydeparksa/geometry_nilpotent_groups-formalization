module

public import QINilpotent.PaperII.ImagePair.Single

/-! The highest long root in type G₂ by two reflections. A further step would give twice or three times the short simple root. -/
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
variable (p : Pair M Y μ x α β 3 0 1)
include p

theorem long_root : -((3:ℝ) • α + (2:ℝ) • β) ∈ adjointWeights M T := by
  have t := Path.mirror_root p.toChamber p.right.1
    (Path.mirror_root p.toChamber p.left.1 p.right.1.2)
  have f : mirror β (mirror α (-β)) = -((3:ℝ) • α + (2:ℝ) • β) := by
    simp only [mirror,LinearMap.neg_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      p.bond.left,p.bond.right,coroot_value p.nz',Nat.cast_one,Nat.cast_ofNat]
    module
  rwa [f] at t

theorem no_short : -(α+((3:ℝ) • α + (2:ℝ) • β)) ∉ adjointWeights M T := by
  intro m
  have t := Path.mirror_root p.toChamber p.right.1 (Path.mirror_root p.toChamber p.left.1 m)
  have f : mirror β (mirror α (-(α+((3:ℝ) • α + (2:ℝ) • β)))) = -(α+α) := by
    simp only [mirror,LinearMap.neg_apply,LinearMap.sub_apply,LinearMap.add_apply,
      LinearMap.smul_apply,smul_eq_mul,p.bond.left,p.bond.right,coroot_value p.nz,
      coroot_value p.nz',Nat.cast_one,Nat.cast_ofNat]
    module
  rw [f] at t
  exact p.reduced p.left t

theorem no_long : -(β+((3:ℝ) • α + (2:ℝ) • β)) ∉ adjointWeights M T := by
  intro m
  have t := Path.mirror_root p.toChamber p.right.1 m
  have f : mirror β (-(β+((3:ℝ) • α + (2:ℝ) • β))) = -((3:ℝ) • α) := by
    simp only [mirror,LinearMap.neg_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      p.bond.right,coroot_value p.nz',Nat.cast_one]
    module
  rw [f] at t
  have v : (3:ℝ) • α ∈ positive M Y := ⟨by
    rw [LinearMap.smul_apply,smul_eq_mul]; exact mul_pos (by norm_num) p.left.1.1,t⟩
  have h := proportional p.toChamber p.left.1 v (by norm_num)
  norm_num at h

theorem g_two : p.HighestRoot ((3:ℝ) • α + (2:ℝ) • β) := by
  refine ⟨p.long_root,?_,?_,?_,?_,p.no_short,p.no_long⟩
  · simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    linarith [p.left.1.1,p.right.1.1]
  · simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    linarith [p.left.1.1,p.right.1.1]
  · norm_num [coroot_value p.nz,p.bond.left]
  · norm_num [coroot_value p.nz',p.bond.right]

end Pair

end QINilpotent.PaperII.Images
