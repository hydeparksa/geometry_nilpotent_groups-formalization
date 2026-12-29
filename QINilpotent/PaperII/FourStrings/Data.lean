module

public import QINilpotent.PaperII.SevenTarget.Theorem
public import QINilpotent.PaperII.SymplecticAction.Flows
public import QINilpotent.PaperII.SymbolLossIdeal.Point

/-! The four consecutive vectors on a double bond with only its short end marked. -/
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

structure Four (M : Subgroup (V ≃ₗ[ℝ] V)) (Y : T) (μ : T →ₗ[ℝ] ℝ) (x : V)
    (α β : T →ₗ[ℝ] ℝ) (P Q : V →L[ℝ] V) : Prop where
  frame : Frame M Y μ x
  mark : Sole M Y μ α
  long : β ∈ nodes M Y
  bond : Bond α β 2 1
  one : UnitLowering M α P
  two : UnitLowering M β Q

namespace Four
variable (d : Four M Y μ x α β P Q)
include d

theorem diff : α ≠ β := by
  intro l
  have t := d.bond.right
  rw [← l,coroot_value d.mark.ne] at t
  norm_num at t

theorem weight₁ : P x ∈ hSpace T (μ-α) := ShortString.lower d.one d.frame.top

theorem weight₂ : Q (P x) ∈ hSpace T (μ-α-β) := ShortString.lower d.two d.weight₁

theorem weight₃ : P (Q (P x)) ∈ hSpace T (μ-α-β-α) := ShortString.lower d.one d.weight₂

theorem up₀ : (P†) x = 0 :=
  Wall.raise_zero d.frame.toChamber d.frame.highest d.mark.node.1.1 d.one.1 d.frame.top

theorem lift₀ : (Q†) x = 0 :=
  Wall.raise_zero d.frame.toChamber d.frame.highest d.long.1.1 d.two.1 d.frame.top

theorem down₀ : Q x = 0 :=
  ShortString.stop d.frame.toChamber d.long d.two d.frame.top d.lift₀
    (d.mark.inactive d.long d.diff.symm)

theorem up₁ : (P†) (P x) = x :=
  (ShortString.next d.frame.toChamber d.mark.node d.one d.frame.top d.up₀ d.mark.value).1

theorem lift₁ : (Q†) (P x) = 0 := by
  rw [ShortString.cross d.frame.toChamber d.long d.two d.mark.node d.one d.diff.symm,
    d.lift₀,map_zero]

end Four

end QINilpotent.PaperII.Images
