module

public import QINilpotent.PaperII.Admissible.Limits
public import QINilpotent.PaperII.Rows.Regular

/-! Compactly supported Lipschitz tests have smooth approximants
with the same Lipschitz constant and a common compact support. -/
@[expose] public section
namespace QINilpotent.PaperII.Admissible
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}

open scoped Pointwise

omit [FiniteDimensional ℝ V] [SecondCountableTopology G] in
theorem regular (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (hf : LipschitzWith k f) (hs : HasCompactSupport f) :
    ∃ (s : Set G) (p : ℕ → G → ℝ), IsCompact s ∧ tsupport f ⊆ s ∧
      (∀ n, tsupport (p n) ⊆ s) ∧ (∀ n, Weak.smooth e (p n)) ∧ (∀ n, LipschitzWith k (p n)) ∧
      ∀ x, Tendsto (fun n => p n x) atTop (𝓝 (f x)) := by
  let s := (closedBall (1 : G) 1)⁻¹ * tsupport f
  have cp : IsCompact s := (compact_ball_one D 1).inv.mul hs
  choose φ hφ using fun n => Mollifier.small e μ
    (ball_mem_nhds (1:G) (Leaf.bump ℝ n).rOut_pos)
  refine ⟨s,fun n => Leaf.leftAvg (φ n) f,cp,?_,?_,
    fun _ => Leaf.leftAvg_smooth H _ hf.continuous,fun _ => Leaf.leftAvg_lip _ hf,?_⟩
  · exact fun x hx => ⟨1,by simp,x,hx,one_mul x⟩
  · intro n
    apply closure_minimal _ cp.isClosed
    intro x h
    by_contra hn
    apply h
    change (∫ y, (φ n).test.val y * f (y*x) ∂μ) = 0
    apply integral_eq_zero_of_ae
    filter_upwards with y
    rw [Pi.zero_apply]
    by_cases m : y ∈ tsupport (φ n).test.val
    · have r : y ∈ closedBall (1:G) 1 := by
        refine ball_subset_closedBall ((ball_subset_ball ?_) (hφ n m))
        change (1:ℝ) / (n+1 : ℝ) ≤ 1
        exact div_le_self zero_le_one (by simp)
      rw [image_eq_zero_of_notMem_tsupport (show y*x ∉ tsupport f from
        fun z => hn ⟨y⁻¹,by simpa using r,y*x,z,inv_mul_cancel_left y x⟩),mul_zero]
    rw [image_eq_zero_of_notMem_tsupport m,zero_mul]
  · intro x
    refine Leaf.leftAvg_limit ?_ hf.continuous x
    intro U hu
    obtain ⟨ε,he,t⟩ := Metric.mem_nhds_iff.mp hu
    filter_upwards [(Leaf.shrink (E := ℝ)).eventually (gt_mem_nhds he)] with n hn
    exact (hφ n).trans ((ball_subset_ball (le_of_lt hn)).trans t)

end QINilpotent.PaperII.Admissible
