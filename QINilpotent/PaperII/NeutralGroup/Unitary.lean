module

public import QINilpotent.PaperII.NeutralGroup.Pointwise

/-! Realise every orthogonal element of the centraliser for
long multiplicities one and three. The two cases use the
same maximum and the same two-column variation. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge
open Rotations
open WallLine

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable (d : Pair G D α)
    {R : Module.End ℝ (rootSpace G T (-α))}
    {L : Module.End ℝ (rootSpace G T (-(α+α)))}

theorem Pair.small_average (r : multiplicity G (α+α) = 1 ∨ multiplicity G (α+α) = 3)
    (R : Module.End ℝ (rootSpace G T (-α))) (a : R ∈ d.system.short.skew) :
    d.system.average R ∈ d.system.central := by
  rcases r with r|r
  · exact d.system.average_one d.compatible r d.pos a
  exact d.system.average_three d.compatible r d.pos (d.products r) a

theorem Pair.unitary (r : multiplicity G (α+α) = 1 ∨ multiplicity G (α+α) = 3)
    (h : d.system.short.Orthogonal R) (c : ∀ z, Commute R (d.system.J z)) :
    ∃ A, ∃ a : A ∈ connected G T, still G α A ∧ action d.closed a α = R := by
  obtain ⟨A,a,k,t⟩ := d.adjust_short h
  have v : still G α (A†) := fun Z => (congrArg (rot (A†)) (k Z)).symm.trans
    (rot_cancel (connected_mem a).1 Z.val)
  obtain ⟨Z,z⟩ := unit_exists d.long
  have e := Rotations.System.central_critical (s := d.system) t
    (fun z => (d.still_commutes (connected_adj a) v z).mul_left (c z))
    (z := ⟨Z,z.1⟩) z.2 (d.small_average r)
  refine ⟨A,a,k,?_⟩
  have l := congrArg (fun W => action d.closed a α * W) e
  rw [← mul_assoc,action_inverse,one_mul,mul_one] at l
  exact l.symm

end QINilpotent.PaperII.DoubleWall
