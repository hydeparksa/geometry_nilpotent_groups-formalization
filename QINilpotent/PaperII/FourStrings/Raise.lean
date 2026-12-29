module

public import QINilpotent.PaperII.FourStrings.Data

/-! The two simple raising operators on the four vectors. The last vector lifts back to the highest one in three steps. -/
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
open Higher.ShortString SymbolTest

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
variable {P Q : V →L[ℝ] V}

namespace Four
variable (d : Four M Y μ x α β P Q)
include d

theorem up₂ : (P†) (Q (P x)) = 0 := by
  rw [ShortString.cross d.frame.toChamber d.mark.node d.one d.long d.two d.diff,
    d.up₁,d.down₀]

theorem lift₂ : (Q†) (Q (P x)) = P x :=
  (ShortString.next d.frame.toChamber d.long d.two d.weight₁ d.lift₁ (by
    rw [LinearMap.sub_apply,d.mark.inactive d.long d.diff.symm,d.bond.right]
    norm_num)).1

theorem up₃ : (P†) (P (Q (P x))) = Q (P x) :=
  (ShortString.next d.frame.toChamber d.mark.node d.one d.weight₂ d.up₂ (by
    rw [LinearMap.sub_apply,LinearMap.sub_apply,d.mark.value,coroot_value d.mark.ne,d.bond.left]
    norm_num)).1

theorem lift₃ : (Q†) (P (Q (P x))) = 0 := by
  rw [ShortString.cross d.frame.toChamber d.long d.two d.mark.node d.one d.diff.symm,d.lift₂]
  exact (ShortString.next d.frame.toChamber d.mark.node d.one d.frame.top d.up₀ d.mark.value).2

theorem nonzero : P (Q (P x)) ≠ 0 := by
  intro t
  apply d.frame.nonzero
  calc
    x = (P†) ((Q†) ((P†) (P (Q (P x))))) := by rw [d.up₃,d.lift₂,d.up₁]
    _ = 0 := by rw [t,map_zero,map_zero,map_zero]

theorem away (k : γ ∈ nodes M Y) (a : γ ≠ α) (b : γ ≠ β) (m : A ∈ rootSpace M T γ) :
    A x = 0 ∧ A (P x) = 0 ∧ A (Q (P x)) = 0 ∧ A (P (Q (P x))) = 0 := by
  have n := d.frame.highest.kills (mem_raising k.1.1 m) d.frame.top
  have v := d.frame.torus.adj_root d.frame.closed d.frame.polar m
  have l := different_nodes d.frame.toChamber k d.mark.node a v d.one.1
  have r := different_nodes d.frame.toChamber k d.long b v d.two.1
  rw [ContinuousLinearMap.adjoint_adjoint] at l r
  simp [apply_br l,apply_br r,n]

end Four

end QINilpotent.PaperII.Images
