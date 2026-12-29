module

public import QINilpotent.PaperII.LocalWeights.Atoms

/-! Countability of the graph values. For a countable supply of
compact balls the local tests reproduce all membership indicators
at once. Every such label then has a fibre of positive measure. -/
@[expose] public section
namespace QINilpotent.PaperII.LocalWeights
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {h : E → W} {k : ℝ≥0} {x : E} {y : W} {r R : ℝ} {a b χ : E → ℝ} {φ ψ : W → ℝ}
variable {η : ContDiffBump x} {C : ℝ}
variable {X : Type*} [MetricSpace X] {g : E → X} {K : Set X}

theorem atom [ProperSpace X] (p : LipschitzWith k h) (d : DifferentiableAt ℝ h x)
    (j : Function.Injective (fderiv ℝ h x)) (t : Typical μ a x) (b : Bounded a) (n : a x ≠ 0)
    (m : ∀ K, IsCompact K → MeasurableSet (g ⁻¹' K))
    (l : Law μ h a) (f : ∀ K, IsCompact K → Law μ h ((g ⁻¹' K).indicator a))
    {u : ℕ → X} (v : DenseRange u)
    (w : ∀ i r, Typical μ ((g ⁻¹' closedBall (u i) (radius r)).indicator a) x) :
    0 < μ (g ⁻¹' {g x}) := by
  by_contra! z
  obtain ⟨η,C,R,ψ,c,hc,r,s,q,hq⟩ := window p d j t b n
  choose i e using fun n => v.exists_dist_lt (g x) (radius_pos n)
  let P (n : ℕ) := closedBall (u (i n)) (radius n)
  have cp (n) : IsCompact (P n) := isCompact_closedBall _ _
  have small (y) (u' : y ≠ g x) : ∀ᶠ n in atTop, y ∉ P n := by
    have l : Tendsto (fun n => 2 * radius n) atTop (𝓝 0) :=
      by simpa using (tendsto_nhdsWithin_iff.mp shrink).1.const_mul 2
    filter_upwards [l.eventually (gt_mem_nhds (dist_pos.mpr u'))] with n a
    intro m
    have b := dist_triangle_right y (g x) (u (i n))
    exact a.not_ge (b.trans ((add_le_add (mem_closedBall.mp m) (e n).le).trans (two_mul _).symm.le))
  have lim := vanish b p.continuous ψ.continuous η m (nonpos_iff_eq_zero.mp z) cp small
  have eq (n' : ℕ) : sample μ η h ((g ⁻¹' P n').indicator a) ψ = sample μ η h a ψ := by
    have y := compare p c hc r s q l (f _ (cp n')) t (w (i n') n') b (restrict b (m _ (cp n')))
    rw [indicator_of_mem (show x ∈ g ⁻¹' P n' from (e n').le)] at y
    exact mul_right_cancel₀ n y.symm
  simp_rw [eq] at lim
  exact hq (tendsto_nhds_unique tendsto_const_nhds lim)

theorem labels [ProperSpace X] (p : LipschitzWith k h)
    (j : ∀ᵐ x ∂μ, Function.Injective (fderiv ℝ h x)) (b : Bounded a)
    (n : ∀ᵐ x ∂μ, a x ≠ 0) (m : ∀ K, IsCompact K → MeasurableSet (g ⁻¹' K))
    (l : Law μ h a) (f : ∀ K, IsCompact K → Law μ h ((g ⁻¹' K).indicator a)) :
    ∃ S : Set X, S.Countable ∧ ∀ᵐ x ∂μ, g x ∈ S := by
  let : Nonempty X := ⟨g 0⟩
  obtain ⟨u,v⟩ := TopologicalSpace.exists_dense_seq X
  have w : ∀ᵐ x ∂μ, ∀ i r, Typical μ ((g ⁻¹' closedBall (u i) (radius r)).indicator a) x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun r => typical
      (restrict b (m _ (isCompact_closedBall _ _)))
  refine ⟨_,countable (μ := μ) m,?_⟩
  filter_upwards [p.ae_differentiableAt,j,typical b,n,w] with x d q t e y
  exact atom p d q t b e m l f v y

end QINilpotent.PaperII.LocalWeights
