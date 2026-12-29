module

public import QINilpotent.PaperII.MarkedPath.Extend

/-! Two full losses at a fork or a short end. Reflection in the path sum tests the larger loss against the outer vertices alone. -/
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

theorem first_step : μ-η ∈ hWeights T := by
  simpa only [mirror,s.head_weight,one_smul] using mirror_weight s.toChamber s.root s.highest.occurs

theorem return_step (m : μ-(η+ξ) ∈ hWeights T) (v : ξ (coroot η) = -2) :
    μ-(η+ξ+η) ∈ hWeights T := by
  have t := mirror_weight s.toChamber s.root m
  rw [mirror,LinearMap.sub_apply,LinearMap.add_apply,v,s.head_weight,
    coroot_value (ne_of_positive s.root),show (1:ℝ)-(2+ -2) = 1 by norm_num,
    one_smul,sub_sub] at t
  exact t

theorem return_root (v : ξ (coroot η) = -2)
    (w : -(η+ξ+η) ∈ adjointWeights M T) : -ξ ∈ adjointWeights M T := by
  have t := Path.mirror_root s.toChamber s.root w
  rw [mirror,LinearMap.neg_apply,LinearMap.add_apply,LinearMap.add_apply,v,
    coroot_value (ne_of_positive s.root),show -(η+ξ+η) - (-((2:ℝ)+ -2+2)) • η = -ξ by module] at t
  exact t

theorem short_step (v : β ∈ nodes M D) (n : β ∉ J) (e : Bond γ β 1 2) :
    μ-(η+(β+β)) ∈ hWeights T := by
  have t := mirror_weight s.toChamber v.1 s.first_step
  rw [mirror,LinearMap.sub_apply,s.inactive v (s.free n),(s.final_pair v n e).right,
    zero_sub,neg_neg,Nat.cast_ofNat,two_smul,sub_sub] at t
  exact t

theorem fork_step (v : β ∈ nodes M D) (n : β ∉ J) (e : Bond γ β 1 1)
    (w : δ ∈ nodes M D) (k : δ ∉ J) (h : Bond γ δ 1 1) (o : β (sharp T δ) = 0) :
    μ-(η+(β+δ)) ∈ hWeights T := by
  have b := mirror_weight s.toChamber v.1 s.first_step
  rw [mirror,LinearMap.sub_apply,s.inactive v (s.free n),(s.final_pair v n e).right,
    zero_sub,neg_neg,Nat.cast_one,one_smul] at b
  have t := mirror_weight s.toChamber w.1 b
  have z : β (coroot δ) = 0 := by rw [coroot,map_smul,o,smul_zero]
  rwa [mirror,LinearMap.sub_apply,LinearMap.sub_apply,z,sub_zero,s.inactive w (s.free k),
    (s.final_pair w k h).right,zero_sub,neg_neg,Nat.cast_one,one_smul,
    sub_sub (μ-η),sub_sub] at t

end Stem

end QINilpotent.PaperII.Higher
