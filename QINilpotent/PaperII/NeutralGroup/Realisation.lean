module

public import QINilpotent.PaperII.NeutralGroup.Sign
public import QINilpotent.PaperII.NeutralGroup.Unitary
public import QINilpotent.PaperII.NeutralGroup.NoReflection

/-! Paper II §12, mult:rotation. Except for the possible sign on
a one-dimensional long space, each Clifford symmetry is induced
by an element of the connected neutral group. -/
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

theorem Pair.central_realisation (h : Symmetry d.system R 1) :
    ∃ B, ∃ b : B ∈ connected G T, action d.closed b α = R := by
  have c (z) : Commute R (d.system.J z) := h.intertwine z
  rcases d.multiplicities with ⟨r,_⟩|⟨r,_⟩|⟨r,_⟩
  · obtain ⟨B,b,_,e⟩ := d.unitary (.inl r) h.short c
    exact ⟨B,b,e⟩
  · obtain ⟨B,b,_,e⟩ := d.unitary (.inr r) h.short c
    exact ⟨B,b,e⟩
  · exact d.exceptional r h.short c

theorem Pair.realisation (h : Symmetry d.system R L)
    (u : multiplicity G (α+α) = 1 → L = 1) :
    ∃ B, ∃ b : B ∈ connected G T, action d.closed b α = R := by
  have p : 1 ≤ multiplicity G (α+α) := Submodule.one_le_finrank_iff.mpr d.long.2
  rcases p.eq_or_lt with r|r
  · rw [u r.symm] at h
    exact d.central_realisation h
  obtain ⟨A,a,m⟩ := d.cancel_long r h
  obtain ⟨B,b,e⟩ := d.central_realisation m
  refine ⟨_,principal_mul a b,?_⟩
  exact (action_mul d.closed a b α).trans (by rw [e,← mul_assoc,action_inverse,one_mul])

include d in
theorem Pair.stabiliser (a : Normalises G T A) (e : a.twist α = α)
    (u : multiplicity G (α+α) = 1 → ∀ Z ∈ rootSpace G T (-(α+α)), rot A Z = Z) :
    ∃ B ∈ connected G T, ∀ X ∈ rootSpace G T (-α), rot B X = rot A X := by
  have l : a.twist (α+α) = α+α := congrArg₂ (· + ·) e e
  obtain ⟨B,b,k⟩ := d.realisation (d.root_symmetry a e l)
    (fun r => LinearMap.ext fun Z => Subtype.ext (u r Z.val Z.property))
  refine ⟨B,b,fun X x => ?_⟩
  have t := congrArg Subtype.val (DFunLike.congr_fun k (⟨X,x⟩ : rootSpace G T (-α)))
  rw [action_apply,rootAction_apply] at t
  exact t

end QINilpotent.PaperII.DoubleWall
