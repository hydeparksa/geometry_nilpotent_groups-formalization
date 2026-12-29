module

public import QINilpotent.PaperII.DoubleWall.Product

/-! Paper II §12. A vector perpendicular to u and all J_z u
stays perpendicular to them after applying a Clifford unit. -/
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
variable {d : Pair G D α}

structure Apart (α : T →ₗ[ℝ] ℝ) (X Y : V →L[ℝ] V) : Prop where
  orth : dot α X Y = 0
  vanish : cross X Y = 0

theorem Apart.flip (h : Apart α X Y) : Apart α Y X :=
  ⟨(dot_symm _ _ _).trans h.orth,by rw [cross_swap X Y,h.vanish,neg_zero]⟩

theorem Apart.dot_zero (h : Apart α X Y) (Z : V →L[ℝ] V) :
    dot α (cliff Z X) Y = 0 := by
  rw [← pair_cross,h.vanish,map_zero,LinearMap.zero_apply]

variable (d : Pair G D α)
include d

theorem Pair.line (u : UnitLowering G α X) (v : Y ∈ rootSpace G T (-α))
    (h : Apart α X Y) (b : UnitLowering G (α+α) B) :
    Apart α (cliff B X) Y := by
  refine ⟨h.dot_zero B,?_⟩
  let Z := cross (cliff B X) Y
  have z := d.long_mem (d.short_mem b.1 u.1) v
  let A := Z - dot (α+α) Z B • B
  have a : A ∈ rootSpace G T (-(α+α)) := Submodule.sub_mem _ z (Submodule.smul_mem _ _ b.1)
  have o : dot (α+α) A B = 0 := by
    unfold A
    rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,b.2,
      mul_one,sub_self]
  have e := h.dot_zero (cross (cliff A X) (cliff B X))
  rw [← d.product u a b.1 o] at e
  unfold A at e
  rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,d.square b.1 u.1,
    b.2,neg_one_smul,map_sub,LinearMap.sub_apply,smul_neg,map_neg (dot _),
    LinearMap.neg_apply,map_smul (dot _),LinearMap.smul_apply,h.orth,smul_zero,
    neg_zero,sub_zero,← pair_cross] at e
  by_contra n
  exact (dot_pos (ne_of_positive d.long) n).ne' e

theorem Pair.line_right (u : UnitLowering G α X) (v : Y ∈ rootSpace G T (-α))
    (h : Apart α X Y) (b : UnitLowering G (α+α) B) :
    Apart α X (cliff B Y) := by
  refine ⟨?_,?_⟩
  · rw [← neg_eq_zero,← cliff_skew,h.dot_zero]
  let Z := cross X (cliff B Y)
  have z := d.long_mem u.1 (d.short_mem b.1 v)
  have e : dot (α+α) Z Z = 0 := by
    conv_lhs => arg 1; unfold Z
    rw [pair_cross,← neg_eq_zero,← cliff_skew]
    have t := congrArg (fun U => dot α U Y) (d.anticommutator z b.1 u.1)
    rw [map_add,LinearMap.add_apply,(d.line u v h b).dot_zero,
      map_smul,LinearMap.smul_apply,h.orth,smul_zero,add_zero] at t
    exact t
  by_contra n
  exact (dot_pos (ne_of_positive d.long) n).ne' e

end QINilpotent.PaperII.DoubleWall
