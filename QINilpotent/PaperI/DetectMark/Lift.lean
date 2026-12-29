module

public import QINilpotent.PaperI.DetectMark.Undo

/-! Lift the ordinary image first to the stable subspace and then through the surjective inner marking. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric
open Cuts PaperII.Weak

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [LieModule.IsNilpotent H H]
    {I : LieIdeal ℝ H} {A : L →ₗ[ℝ] H} (b : FirstMap e A I)
    {U J : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup J] [Module ℝ J]
    (V : Piece I (second I) U) (E : Submodule ℝ U) (p : H →ₗ[ℝ] J)
    (kill : ∀ a b : H, p ⁅a,b⁆ = 0)

include b kill in
theorem lift_marking :
    ∃ Y : Image E (p.comp V.s) →ₗ[ℝ] L, ∀ v, Y v ∈ FirstMap.over A V E ∧
      p (A (Y v)) = v.val := by
  obtain ⟨j,hj⟩ := (FirstMap.marking A V).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (b.marking_onto V))
  let T := E.subtype.comp (Detection.lift E (p.comp V.s))
  refine ⟨(FirstMap.inner A I).subtype.comp (j.comp T),fun v => ?_⟩
  have x : V.p (A (j (T v)).val) = T v := LinearMap.congr_fun hj _
  have hx : A (j (T v)).val ∈ I := (j (T v)).property
  refine ⟨⟨(j (T v)).property,?_⟩,?_⟩
  · change V.p (A (j (T v)).val) ∈ E
    rw [x]
    exact (Detection.lift E (p.comp V.s) v).property
  · change p (A (j (T v)).val) = v.val
    rw [← V.descend p (kill_second p kill I) _ hx,x]
    exact congrArg Subtype.val (onto_lift E (p.comp V.s) v)

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {n c : ℕ} (C : CentralFiltration e c) (W : Free.Model D n) (le : c ≤ n)
    [FiniteDimensional ℝ L]

omit [LieModule.IsNilpotent H H] in
theorem hom_over (Y : D →ₗ[ℝ] L) (hy : ∀ v, Y v ∈ FirstMap.over A V E) (x : W.G) :
    W.hom C le Y x ∈ b.DOver V C E := by
  obtain ⟨w,rfl⟩ := words_onto W.H x
  induction w with
  | nil => rw [wordPoint,map_one]; exact Subgroup.one_mem _
  | cons a w ih =>
    rw [wordPoint,map_mul,W.hom_lift]
    exact Subgroup.mul_mem _ ih ((C.exp_mem (b.over_closed V E) _).mpr (hy a))

end QINilpotent.PaperI.Geometry
