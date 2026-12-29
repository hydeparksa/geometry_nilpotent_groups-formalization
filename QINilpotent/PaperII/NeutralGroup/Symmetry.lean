module

public import QINilpotent.PaperII.NeutralGroup.Fit

/-! A symmetry of the Clifford action consists of the two
orthogonal parameter maps. The root stabiliser and the
connected neutral group give such pairs. -/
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

structure Symmetry {U Z : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z] (s : Rotations.System U Z)
    (R : Module.End ℝ U) (L : Module.End ℝ Z) : Prop where
  short : s.short.Orthogonal R
  long : s.long.Orthogonal L
  intertwine : ∀ z, R * s.J z = s.J (L z) * R

theorem Pair.root_symmetry (a : Normalises G T A)
    (u : a.twist α = α) (v : a.twist (α+α) = α+α) :
    Symmetry d.system (rootAction d.closed a u) (rootAction d.closed a v) := by
  refine ⟨rootAction_orthogonal _ _ _ d.ne,
    rootAction_orthogonal _ _ _ (ne_of_positive d.long),fun z => ?_⟩
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  simp only [mul_apply_eq_comp,rootAction_apply,d.J_apply,cliff_apply,
    rot_br a.orthogonal,rot_adj]

theorem Pair.symmetry (a : A ∈ connected G T) :
    Symmetry d.system (action d.closed a α) (action d.closed a (α+α)) :=
  d.root_symmetry _ ((connected_mem a).2.trivial (connected_mem a).1 α)
    ((connected_mem a).2.trivial (connected_mem a).1 (α+α))

theorem Symmetry.mul {U Z : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z] {s : Rotations.System U Z}
    {R S : Module.End ℝ U} {L M : Module.End ℝ Z} (h : Symmetry s R L) (g : Symmetry s S M) :
    Symmetry s (R * S) (L * M) := by
  refine ⟨h.short.mul g.short,h.long.mul g.long,fun z => ?_⟩
  rw [mul_assoc,g.intertwine,← mul_assoc,h.intertwine,mul_assoc,mul_apply_eq_comp]

theorem Pair.adjust_long (h : d.system.long.Orthogonal L) :
    ∃ A, ∃ a : A ∈ connected G T,
      d.system.long.Critical (action d.closed (connected_adj a) (α+α) * L) d.system.long.skew := by
  apply fit d.closed (ne_of_positive d.long) _ (connected_compact d.closed T)
    (principal_one _) (Set.Subset.rfl) h
  intro M m
  have t := d.system.lift_action m
  have e : d.system.lift M ∈ LinearMap.range (onRoot d.closed α) := by
    rw [d.neutral_image]
    exact ⟨_,t⟩
  obtain ⟨B,b⟩ := e
  have u := d.acts B
  rw [b] at u
  exact ⟨B,u.unique t d.pos,fun _ a s => principal_mul a (connected_flow d.closed B s)⟩

end QINilpotent.PaperII.DoubleWall
