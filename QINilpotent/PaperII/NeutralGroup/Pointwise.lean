module

public import QINilpotent.PaperII.NeutralGroup.Symmetry

/-! For variations in the centraliser, maximise over connected
neutral rotations that fix the long root space pointwise. -/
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

def still (G : Subgroup (V ≃ₗ[ℝ] V)) (α : T →ₗ[ℝ] ℝ) (A : V →L[ℝ] V) :=
  ∀ Z : rootSpace G T (-(α+α)), rot A Z.val = Z.val

theorem still_closed (G : Subgroup (V ≃ₗ[ℝ] V)) (α : T →ₗ[ℝ] ℝ) :
    IsClosed {A | still G α A} := by
  rw [show {A | still G α A} = ⋂ Z : rootSpace G T (-(α+α)), {A | rot A Z.val = Z.val} by
    ext; simp [still]]
  exact isClosed_iInter fun _ => isClosed_eq (rot_cont _) continuous_const

theorem Pair.still_commutes (a : A ∈ connected G T) (k : still G α A)
    (Z : rootSpace G T (-(α+α))) : Commute (action d.closed a α) (d.system.J Z) := by
  have e : action d.closed a (α+α) Z = Z := Subtype.ext (k Z)
  have t := (d.symmetry a).intertwine Z
  rw [e] at t
  exact t

theorem Pair.central_flow (m : R ∈ d.system.central) :
    ∃ B : skewCentraliser G T, onRoot d.closed α B = R ∧
      ∀ t, still G α (flow B.val t) := by
  obtain ⟨B,rfl⟩ := (show R ∈ LinearMap.range (onRoot d.closed α) by
    rw [d.neutral_image]; exact d.system.central_le m)
  have e := (d.acts B).unique (M := 0) m d.pos
  refine ⟨B,rfl,fun t Z => ?_⟩
  rw [rot_flow (d.closed.skew_iff.mp B.property.2).2]
  exact Strings.fixed (congrArg Subtype.val (DFunLike.congr_fun e Z)) t

theorem Pair.adjust_short (h : d.system.short.Orthogonal R) :
    ∃ A, ∃ a : A ∈ connected G T, still G α A ∧
      d.system.short.Critical (action d.closed (connected_adj a) α * R) d.system.central := by
  let S := connected G T ∩ {A | still G α A}
  have k := (connected_compact d.closed T).inter_right (still_closed G α)
  have i : (1 : V →L[ℝ] V) ∈ S := ⟨principal_one _,fun _ => rot_one _⟩
  have j : S ⊆ connected G T := Set.inter_subset_left
  have u := fit d.closed d.ne S k i j h (P₀ := d.system.central)
  obtain ⟨A,a,p⟩ := u (by
    intro L m
    obtain ⟨B,b,v⟩ := d.central_flow m
    exact ⟨B,b,fun C c t => ⟨principal_mul c.1 (connected_flow d.closed B t),
      fun Z => by rw [rot_mul,v t Z,c.2 Z]⟩⟩)
  exact ⟨A,a.1,a.2,p⟩

end QINilpotent.PaperII.DoubleWall
