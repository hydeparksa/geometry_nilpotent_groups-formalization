module

public import QINilpotent.PaperII.Jumps.Pointwise

/-! For almost every line and level the entire fibre lies on the
chosen sheets and misses the critical sheets. The sum of the signed
contributions is measurable and vanishes almost everywhere. -/
@[expose] public section
namespace QINilpotent.PaperII.Jumps
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Counts Crossing Swept

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
    {K : Set G} {r t u : ℝ} {w : G} {C : ℝ≥0}
    {S : Set G} {d ε : ℝ} {τ : G → ℝ}
    [IsHaarMeasure μ]
variable {ι : Type*} [Countable ι] {B : ι → Set G}
    {ρ : G → ℝ} (q : ∀ j, Sheet H F f v (B j)) {R : ι → ℝ}

omit [FiniteDimensional ℝ V] in
theorem typical (l : LocallyLipschitz F) (b : LocallyLipschitz f) (k : HasCompactSupport f)
    (cover : ∀ᵐ x ∂μ, x ∈ tsupport f → ∃ j, x ∈ B j) :
    ∀ᵐ w ∂μ, ∀ᵐ t : ℝ, Good q w t := by
  filter_upwards [avoid H v l b k.isCompact cover] with w h
  have n : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  have z : ∀ᵐ t : ℝ, ∀ j ∈ active H.horizontal v F f B w t, (q j).orientation ≠ 0 := by
    refine ae_all_iff.mpr fun j => ?_
    by_cases d : (q j).orientation = 0
    · filter_upwards [(q j).critical_null w l.continuous d] with t y m using (y m).elim
    exact Eventually.of_forall fun _ _ => d
  filter_upwards [h,n,z] with t m a d
  exact ⟨a,fun x r p e => m x (subset_tsupport f (fun g => a (e.symm.trans g))) r p e,d⟩

theorem zero_ae (c : Coordinate H.horizontal v τ)
    (u : LocallyLipschitz F) (b : LocallyLipschitz f) (k : HasCompactSupport f)
    (l : LocallyIntegrable ρ μ) (p : Local μ F ρ)
    (ds : Pairwise (Function.onFun Disjoint B))
    (cover : ∀ᵐ x ∂μ, x ∈ tsupport f → ∃ j, x ∈ B j)
    (z : ∀ j, Constant μ F ρ (q j).source (q j).target (R j)) :
    ∀ᵐ y ∂Sheet.product μ τ, ∑' j, (q j).contribution (R j) y = 0 := by
  have m (j) : Measurable ((q j).contribution (R j)) :=
    measurable_const.indicator (Swept.measurable H v u.continuous b.continuous (q j).compact)
  apply (ae_prod_iff_ae_ae (measurableSet_eq_fun (Measurable.tsum m) measurable_const)).mpr
  apply ae_restrict_of_ae
  filter_upwards [typical q u b k cover] with w h
  filter_upwards [h] with t g
  exact g.zero c u.continuous b.continuous k l p ds z

end QINilpotent.PaperII.Jumps
