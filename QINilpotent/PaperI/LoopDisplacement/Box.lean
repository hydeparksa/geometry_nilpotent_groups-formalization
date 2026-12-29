module

public import QINilpotent.PaperI.LoopDisplacement.Coefficient

/-! Uniformly bounded representatives for conjugates after dividing by the effective displacement scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {n : ℕ} (C : CentralFiltration e n)
    {N : Submodule ℝ L} {J : Subgroup G} (m : e.matches J N)
    {c : ℕ} (F : Geometry.Free.Model N c) (le : n ≤ c)
variable {X Y : L} {Z : F.L} {a b d : ℝ} (hX : X ∈ N)
    (hz : Z ∈ stratum F.e F.i 1) (hy : F.linear C le N.subtype Z = Y)

include hz hy
theorem conjugate_box (x : N) (rel : Relative e x.val Y b d) (K : ℝ) :
    ∃ B : Set F.G, IsCompact B ∧ ∀ R s t : ℝ, 1 ≤ R → |s| ≤ K*R → |t| ≤ R^b →
      ∃ g ∈ B, F.hom C le N.subtype (F.D.δ (R^d) g) =
        e.exp (s • x.val) * e.exp (t • Y) * (e.exp (s • x.val))⁻¹ := by
  let A := sourceTerm F.e (F.i x) Z
  let M := ∑ j ∈ Finset.range n, K^j * ‖A j‖
  refine ⟨_,(isCompact_closedBall (0 : F.L) M).image F.e.exp.continuous,?_⟩
  intro R s t hR hs ht
  have hr : 0 < R := by linarith
  let r := coefficient e x.val Y d R s t
  let L₀ := ∑ j ∈ Finset.range n, r j • A j
  have hb : L₀ ∈ Metric.closedBall 0 M := by
    rw [Metric.mem_closedBall,dist_zero_right]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (coefficient_bound rel hR hs ht j) (norm_nonneg _)
  refine ⟨F.e.exp L₀,mem_image_of_mem _ hb,?_⟩
  rw [← F.D.linear_exp _ (by positivity),← F.exp_linear,← source_conj C le_rfl]
  apply congrArg e.exp
  unfold L₀ Scaling.expansion
  rw [_root_.map_sum,_root_.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold A
  rw [map_smul,F.H.weight (term_degree F hz x j) (by positivity),
    map_smul,map_smul,term_map C F le hy x]
  simp only [r,coefficient]
  split_ifs with h
  · rw [h,smul_zero,smul_zero,smul_zero]
  rw [smul_smul,div_mul_cancel₀ _ (by positivity)]

end QINilpotent.PaperI.Loops
