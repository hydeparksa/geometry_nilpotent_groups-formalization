module

public import QINilpotent.PaperII.Carnot.Layers

/-! A homogeneous basis and the Jacobian of dilations. Layer indices
start at zero, so a basis vector from index j has weight j + 1. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified
open Module NNReal MeasureTheory Measure Filter Topology Metric Set
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]

omit [FiniteDimensional ℝ L] in
include H in
theorem internal : DirectSum.IsInternal (fun j : Fin c => stratum e i j) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (H.independent.comp Fin.val_injective)
  apply top_unique
  rw [← H.total]
  apply iSup_le
  intro j
  by_cases h : j < c
  · exact le_iSup (fun k : Fin c => stratum e i k) ⟨j,h⟩
  · rw [H.higher_zero (le_of_not_gt h)]
    exact bot_le

abbrev Index (_H : Stratified e D i c) :=
  Σ j : Fin c, Fin (finrank ℝ (stratum e i j))

noncomputable def adapted : Basis H.Index ℝ L :=
  H.internal.collectedBasis (fun _ => Module.finBasis ℝ _)

theorem adapted_mem (a : H.Index) : H.adapted a ∈ stratum e i a.1 :=
  H.internal.collectedBasis_mem (fun _ => Module.finBasis ℝ _) a

noncomputable def dimension (_H : Stratified e D i c) :=
  ∑ j : Fin c, (j.val+1) * finrank ℝ (stratum e i j)

omit [FiniteDimensional ℝ L] in
theorem dimension_sum : (∑ a : H.Index, (a.1.val+1)) = H.dimension := by
  rw [Fintype.sum_sigma]
  simp [dimension,mul_comm]

theorem det_dilation {r : ℝ} (hr : 0 < r) :
    (D.linear e r).det = r ^ H.dimension := by
  let A := (D.linear e r).toLinearMap
  have eq : LinearMap.toMatrix H.adapted H.adapted A =
      Matrix.diagonal (fun a : H.Index => r ^ (a.1.val+1)) := by
    ext a b
    rw [LinearMap.toMatrix_apply,show A (H.adapted b) = _ from H.weight (H.adapted_mem b) hr,
      map_smul,Basis.repr_self,Matrix.diagonal_apply,smul_apply]
    by_cases h : a = b
    · simp [h]
    · simp [h]
  change A.det = _
  rw [← LinearMap.det_toMatrix H.adapted,eq,Matrix.det_diagonal,
    Finset.prod_pow_eq_pow_sum,H.dimension_sum]

end QINilpotent.PaperII.Stratified
