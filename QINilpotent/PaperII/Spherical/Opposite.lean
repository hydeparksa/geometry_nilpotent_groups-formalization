module

public import QINilpotent.PaperII.Spherical.Source

/-! Negated adjoints exchange the two highest lines and preserve the word relations. -/
@[expose] public section
namespace QINilpotent.PaperII.Spherical
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Images

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z J J' K : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {t s : ℝ}

omit [FiniteDimensional ℝ V] in
theorem dual_br_aux (A B : V →L[ℝ] V) : br (-A) (-B) = br A B := by
  rw [map_neg br,LinearMap.neg_apply,map_neg,neg_neg]

theorem dual_br (A B : V →L[ℝ] V) : br (-(A†)) (-(B†)) = -((br A B)†) := by
  rw [dual_br_aux,br_adj,← br_skew]

namespace Context
variable (d : Context M Y μ α x)

noncomputable def opposite (m : y ∈ hSpace T (mirror α μ)) : Peak d.rules V where
  top := y
  F i := (-(i.val†)).toLinearMap
  E i := (-i.val).toLinearMap
  killed i := by
    change -(i.val y) = 0
    rw [d.stops i.property m,neg_zero]
  marked i j := by
    change br (-i.val) (-(j.val†)) y = (dot α i.val j.val * μ (coroot α)) • y
    rw [dual_br_aux,br_skew,neg_apply,d.mark_line j.property i.property d.bottom_line m,
      mirror_value d.ne,dot_symm α j.val,mul_neg,neg_smul,neg_neg]
  move i j k v := by
    have e : br (br (-i.val) (-(j.val†))) (-(k.val†)) =
        (1:ℝ) • (-((br (br (i.val†) j.val) k.val)†)) := by
      rw [one_smul,← dual_br,← dual_br,ContinuousLinearMap.adjoint_adjoint]
    exact apply_br e v

theorem opposite_positive (m : y ∈ hSpace T (mirror α μ)) :
    (d.opposite m).Positive (innerₗ V) := by
  refine ⟨fun _ a => inner_self_eq_zero.mp a,fun y z => real_inner_comm _ _,?_⟩
  intro i v w
  change ⟪v,-(i.val†) w⟫ = ⟪-(i.val v),w⟫
  rw [inner_neg_right,inner_neg_left,ContinuousLinearMap.adjoint_inner_right]

end Context

end QINilpotent.PaperII.Spherical
