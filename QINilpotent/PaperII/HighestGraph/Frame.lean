module

public import QINilpotent.PaperII.ThreeChain.Conclusion
public import QINilpotent.PaperII.WittFrame.Comparison

/-! The common linear algebra of the vector and quartic strings in Paper II §14. Only commutators of length at most three enter. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {E : Type*} [LieRing E] [LieAlgebra ℝ E]
    {P : PeriodicModel.Pair ℝ E} {q : ℝ} {a b : E}

noncomputable def mixedParameter (u v w : U) : U :=
  spin u v w - (2 * ⟪u,v⟫) • w

structure Frame (P : PeriodicModel.Pair ℝ E) (U : Type*)
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (q : ℝ) where
  p : E
  highest : p ∈ P.P
  live : p ≠ 0
  F : U →ₗ[ℝ] E
  R : U →ₗ[ℝ] E
  low : ∀ u, F u ∈ P.k
  high : ∀ u, R u ∈ P.k
  total : ∀ Z : Submodule ℝ E, (∀ u, F u ∈ Z) → (∀ u, R u ∈ Z) →
    (∀ u v, ⁅R u,F v⁆ ∈ Z) → P.k ≤ Z
  kill : ∀ u, ⁅R u,p⁆ = 0
  weight : ∀ u v, ⁅⁅R u,F v⁆,p⁆ = (⟪u,v⟫ * q) • p
  mixed : ∀ u v w, ⁅⁅R u,F v⁆,F w⁆ = F (mixedParameter u v w)

theorem mixedParameter_same (u : U) (hu : ‖u‖ = 1) (w : U) :
    mixedParameter u u w = (-2 : ℝ) • w := by
  rw [mixedParameter,Koszul.spin,sub_self,smul_zero,real_inner_self_eq_norm_sq,hu,one_pow,mul_one,
    zero_sub,neg_smul]

namespace Data
variable (d : Data M D α U)

include d in
theorem parameter : ∃ u : U, ‖u‖ = 1 := by
  obtain ⟨A,a,n⟩ := mem_adjointWeights.mp d.pos.2
  rw [← d.range] at a
  obtain ⟨u,e⟩ := a
  have g : u ≠ 0 := by
    intro z
    rw [z,map_zero] at e
    exact n e.symm
  exact ⟨‖u‖⁻¹ • u, by rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr g)]⟩

theorem mixedParameter_lower (u v w : U) :
    br (br ((d.lower u)†) (d.lower v)) (d.lower w) = d.lower (mixedParameter u v w) := by
  have g := d.rotation_bracket u v w
  rw [Strings.rotation,d.inner] at g
  rw [mixedParameter,map_sub,map_smul,← g,map_sub,LinearMap.sub_apply,map_smul,
    LinearMap.smul_apply,lower_relation d.ne (d.member w)]
  module

end Data

end QINilpotent.PaperII.RankOne
