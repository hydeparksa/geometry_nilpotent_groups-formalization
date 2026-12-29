module

public import QINilpotent.PaperII.WallLine.Internal

/-! For a one-dimensional root space the neutral skew
operators vanish on the wall. It suffices to check this on the
highest line and to commute past the single lowering. -/
@[expose] public section
namespace QINilpotent.PaperII.WallLine
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit Wall Envelope

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

structure Thin (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (μ α : T →ₗ[ℝ] ℝ)
    (X : V →L[ℝ] V) : Prop extends Data G D μ α where
  unit : UnitLowering G α X
  multiple : ∀ Z ∈ rootSpace G T (-α), Z = dot α Z X • X

theorem neutral_line (z : Z ∈ rootSpace G T 0) (k : Z† = -Z)
    (line : finrank ℝ (hSpace T μ) = 1) (m : x ∈ hSpace T μ) : Z x = 0 := by
  by_cases n : x = 0
  · rw [n,map_zero]
  have l := line_eq (E := hSpace T μ) m n line
  have a : Z x ∈ ℝ ∙ x := l ▸ preserves_neutral z x m
  obtain ⟨r,h⟩ := Submodule.mem_span_singleton.mp a
  have e := ContinuousLinearMap.adjoint_inner_left Z x x
  rw [k,show (-Z) x = -(Z x) from rfl,inner_neg_left,← h,real_inner_smul_left,
    real_inner_smul_right] at e
  have t := (mul_eq_zero.mp (show r * ⟪x,x⟫ = 0 by linarith)).resolve_right
    (inner_self_ne_zero.mpr n)
  rw [← h,t,zero_smul]

namespace Thin
variable (d : Thin G D μ α X)
include d

theorem reach (h : hSpace T μ ≤ E) (p : X ∈ preserving E) : piece μ {α} ≤ E := by
  apply d.minimal d.single h
  rintro _ rfl Z z
  rw [d.multiple Z z]
  exact Submodule.smul_mem _ _ p

theorem central (z : Z ∈ rootSpace G T 0) (k : Z† = -Z) : Commute Z X := by
  have b := root_bracket d.closed z d.unit.1
  rw [zero_add] at b
  have t := d.multiple _ b
  rw [dot_symm,dot_apply,Edge.skew_zero k,mul_zero,zero_smul,br_eq] at t
  exact sub_eq_zero.mp t

theorem trivial (z : Z ∈ rootSpace G T 0) (k : Z† = -Z) :
    compress (piece μ {α}) (piece μ {α}) Z = 0 := by
  have c := d.central z k
  have ez : piece μ {α} ≤ Z.toLinearMap.ker := by
    refine d.reach (fun _ m => neutral_line z k d.line m) ?_
    intro x h
    change (Z*X) x = 0
    rw [c.eq]
    exact (congrArg X (show Z x = 0 from h)).trans (map_zero X)
  apply compress_zero
  intro x h
  rw [show Z x = 0 from ez h]
  exact Submodule.zero_mem _

end Thin

end QINilpotent.PaperII.WallLine
