module

public import QINilpotent.PaperII.Propagation.Conclusion

/-! Paper II §12. A short root and its double. The
normalisations of their two parameter spaces differ by a factor
of four, and the long coroot is half the short one. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

structure Pair (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (α : T →ₗ[ℝ] ℝ) : Prop
    extends Chamber G D where
  short : α ∈ positive G D
  long : α + α ∈ positive G D

theorem double_factor (α : T →ₗ[ℝ] ℝ) : factor (α+α) = 4 * factor α := by
  simp only [factor,map_add,LinearMap.add_apply]
  ring

theorem double_coroot (α : T →ₗ[ℝ] ℝ) : coroot α = (2 : ℝ) • coroot (α+α) := by
  rw [coroot,coroot,double_factor,map_add,← two_smul ℝ,smul_smul,smul_smul,mul_inv_rev]
  congr 1
  ring

variable (d : Pair G D α)
include d

theorem Pair.ne : α ≠ 0 := ne_of_positive d.short

theorem Pair.half : α (coroot (α+α)) = 1 := by
  have t := coroot_value d.ne
  rw [double_coroot α,map_smul,smul_eq_mul] at t
  linarith

theorem Pair.no_triple (z : Z ∈ rootSpace G T (-(α+α))) (u : X ∈ rootSpace G T (-α)) :
    br Z X = 0 := by
  by_contra n
  have h : (3 : ℝ) • α ∈ positive G D := by
    refine ⟨?_,mem_adjointWeights.mpr ⟨_,?_,n⟩⟩
    · rw [LinearMap.smul_apply,smul_eq_mul]
      exact mul_pos (by norm_num) d.short.1
    rw [show (3 : ℝ) • α = (α+α)+α by
      rw [show (3 : ℝ) = 2+1 by norm_num,add_smul,two_smul,one_smul],neg_add]
    exact root_bracket d.closed z u
  have k := proportional d.toChamber d.short h (by norm_num)
  norm_num at k

theorem Pair.many : 2 ≤ multiplicity G α := by
  have p := Submodule.one_le_finrank_iff.mpr d.short.2
  change 1 ≤ multiplicity G α at p
  by_contra! h
  exact line_reduced d.toChamber d.short (by omega) d.long.2

end QINilpotent.PaperII.DoubleWall
