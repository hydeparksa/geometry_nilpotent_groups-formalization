module

public import QINilpotent.PaperI.VariationWords.Uniqueness

/-! The free substitution acts on words and commutes with the lifting of horizontal curves. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

variable (U : Substitution H) [IsIsometricSMul G G]

omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem map_word (A : V →ₗ[ℝ] V) (w : List V) :
    wordPoint H (w.map A) = U.act A (wordPoint H w) := by
  induction w with
  | nil => simp [wordPoint]
  | cons v w ih => rw [List.map_cons,wordPoint,wordPoint,ih,map_mul,U.lift]

theorem act_lip (A : V →ₗ[ℝ] V) : ∃ K, LipschitzWith K (U.act A) := by
  obtain ⟨C,hC,h⟩ := U.uniform
  let L := A.toContinuousLinearMap
  have b : ∀ v, ‖A v‖ ≤ (‖L‖ + 1) * ‖v‖ :=
    fun v => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))
  exact ⟨⟨C * (‖L‖ + 1),by positivity⟩,LipschitzWith.of_dist_le_mul (h A _ (by positivity) b)⟩

theorem map_arc (A : V →ₗ[ℝ] V) {K : ℝ≥0} {p : ℝ → V} (hp : LipschitzWith K p) :
    arc H (A ∘ p) = (U.act A) ∘ arc H p := by
  obtain ⟨_,ha⟩ := act_lip U A
  obtain ⟨one,⟨_,hl⟩,k⟩ := arc_spec H hp
  have hA : LipschitzWith ‖A.toContinuousLinearMap‖₊ A := A.toContinuousLinearMap.lipschitzWith
  obtain ⟨zero,⟨_,hg⟩,q⟩ := arc_spec H (hA.comp hp)
  refine lifts_eq H hg (ha.comp hl) (by simp [one,zero]) (fun t => ?_)
  simp only [q,Function.comp_apply,U.proj,k,map_sub]

end QINilpotent.PaperI.Geometry.Variation
