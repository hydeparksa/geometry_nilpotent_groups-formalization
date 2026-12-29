module

public import QINilpotent.PaperII.WallLine.Polynomial

/-! A representative reversing the unique lowering squares
to the identity on the wall. It intertwines the skew generator
with its adjoint, and hence does the same for every polynomial. -/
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

namespace Thin
variable (d : Thin G D μ α X)
include d

theorem square (a : A ∈ operators (K G)) (p : A ∈ preserving (hSpace T μ))
    (h : rot A X = -X) (b : x ∈ piece μ {α}) : A (A x) = x := by
  let M := (A*A).toLinearMap.eqLocus LinearMap.id
  suffices piece μ {α} ≤ M from this b
  refine d.reach ?_ ?_
  · obtain ⟨y,m,n⟩ := d.unit_top
    have e := line_eq m (norm_ne_zero_iff.mp (by rw [n]; exact one_ne_zero)) d.line
    obtain ⟨r,l⟩ := Submodule.mem_span_singleton.mp (show A y ∈ ℝ ∙ y from e ▸ p y m)
    have z := orthogonal_norm (mem_K.mp a).2 y
    rw [← l,norm_smul,n,mul_one,Real.norm_eq_abs] at z
    have w : r*r = 1 := by rw [← pow_two,← sq_abs,z,one_pow]
    rw [e,Submodule.span_singleton_le_iff_mem]
    change A (A y) = y
    rw [← l,map_smul,← l,smul_smul,w,one_smul]
  intro y m
  have t := commutes_of_rot (operators_mul a a) (X := X)
    (by rw [rot_mul,h,map_neg,h,neg_neg])
  change ((A*A)*X) y = X y
  rw [← t.eq]
  exact congrArg X (show (A*A) y = y from m)

theorem symmetric (a : A ∈ operators (Face.stabiliser G (piece μ {α})))
    (p : A ∈ preserving (hSpace T μ)) (h : rot A X = -X) :
    let E := piece μ {α}
    (compress E E A)† = compress E E A := by
  intro E
  obtain ⟨o,m⟩ := member.mp a
  rw [compress_adj]
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  rw [compress_value (member.mp (adj_mem_stab a)).2,compress_value m]
  have z := congrArg (A†) (d.square o p h v.property)
  change (A† * A) (A v.val) = (A†) v.val at z
  rw [(mem_K.mp o).2] at z
  exact z.symm

theorem reverse_axis (a : A ∈ operators (Face.stabiliser G (piece μ {α})))
    (h : rot A X = -X) :
    let E := piece μ {α}
    (compress E E (X-X†))† * compress E E A =
      compress E E A * compress E E (X-X†) := by
  intro E
  have m : X-X† ∈ preserving E := Submodule.sub_mem _ (down d.unit.1) (d.up d.unit.1)
  have f : rot A (X-X†) = (X-X†)† := by
    rw [map_sub,← rot_adj,h,map_neg,skew_difference,neg_sub_neg,neg_sub]
  rw [compress_adj,← compress_mul _ (member.mp a).2,← compress_mul _ m,← f,
    rot_eq,mul_assoc,(mem_K.mp (member.mp a).1).2,mul_one]

end Thin

end QINilpotent.PaperII.WallLine
