module

public import QINilpotent.PaperII.Face.Signed

/-! Horizontal negation belongs to the compact stabiliser of
every subspace. Hence a surviving class fixed by this stabiliser has
weight at least two. -/
@[expose] public section
namespace QINilpotent.PaperII.Face
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler Stratified Retract Detection Coercivity
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {E F : Submodule ℝ V} {P Q X : V →L[ℝ] V} {B : L →L[ℝ] L}
    {T : Submodule ℝ (V →L[ℝ] V)} {Y Z : T} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}
    {M : Subgroup (V ≃ₗ[ℝ] V)} {α β μ ν : T →ₗ[ℝ] ℝ}

theorem negation (H : Stratified e D i c) :
    Realises H (LinearEquiv.neg ℝ) (signed H (-1)) := by
  have l := signed_lift H (-1)
  have eq : (-1:ℝ) • (1 : V →L[ℝ] V) = operator (LinearEquiv.neg ℝ) := by
    rw [neg_one_smul]
    rfl
  rw [eq] at l
  exact l.realise H

theorem negation_mem (H : Stratified e D i c) : LinearEquiv.neg ℝ ∈ K (fullGroup H.horizontal) := by
  apply mem_operators.mp
  apply mem_K.mpr
  refine ⟨mem_operators.mpr ((negation H).mem H),?_⟩
  change (-1 : V →L[ℝ] V)† * (-1) = 1
  rw [map_neg,neg_mul_neg,show (1 : V →L[ℝ] V)† = 1 from star_one _,one_mul]

theorem even_weight {x : cycles e D n j}
    (h : Retract.Witness H (fullGroup H.horizontal) E x) : Even j := by
  have d := h.invariant _ (negation_mem H) (fun _ m => E.neg_mem m) _ (negation H)
  rw [signed_action H _ x.property.2] at d
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℝ) ≠ 1)).mp
  by_contra f
  apply h.live
  apply ((boundaries H n j).smul_mem_iff (sub_ne_zero.mpr f)).mp
  rw [sub_smul ((-1:ℝ)^j) 1 x.val,one_smul ℝ x.val]
  exact d

theorem weight_two {x : cycles e D n j}
    (h : Retract.Witness H (fullGroup H.horizontal) E x) : 2 ≤ j := by
  have p := h.positive
  obtain ⟨k,hk⟩ := even_weight h
  omega

end QINilpotent.PaperII.Face
