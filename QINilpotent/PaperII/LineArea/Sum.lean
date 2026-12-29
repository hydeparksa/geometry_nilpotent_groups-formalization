module

public import QINilpotent.PaperII.LineArea.Flux

/-! The sheet contributions are absolutely summable in the
integral. Their sum recovers the flux even when opposite
orientations occur on overlapping target sets. -/
@[expose] public section
namespace QINilpotent.PaperII.Crossing.Sheet
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Swept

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
    (q : ∀ j, Sheet H F f v (B j)) {R : ι → ℝ}

theorem decomposition (c : Coordinate H.horizontal v τ) (l : LocallyLipschitz F)
    (a : Weak.smooth e f) (m : MeasurableSet s) (k : IsCompact K)
    (sub : ∀ j, B j ⊆ K) (ds : Pairwise (Function.onFun Disjoint B))
    (cover : ∀ᵐ x ∂μ, x ∈ K → ∃ j, x ∈ B j)
    (z : ∀ j, Counts.Constant μ F (s.indicator (signed e D F)) (q j).source (q j).target (R j)) :
    (∫ x in K, s.indicator (flux H F f v) x ∂μ) =
      ∫ p, ∑' j, (q j).contribution (R j) p ∂product μ τ := by
  have b := (local_smooth H a).continuous
  have h : (⋃ j, B j) ⊆ K := iUnion_subset sub
  have w : K =ᵐ[μ] ⋃ j, B j := by
    filter_upwards [cover] with x hx
    exact ⟨fun u => mem_iUnion.mpr (hx u),fun u => h u⟩
  have t := (((flux_local H μ l a v).indicator m).integrableOn_isCompact k).mono_set h
  have d (j) := (q j).compact.measurableSet
  have u := Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (fun j => (q j).contribution_norm c l.continuous b (z j))
    (hasSum_integral_iUnion d ds t.norm).summable
  rw [setIntegral_congr_set w,integral_iUnion d ds t,
    ← integral_tsum_of_summable_integral_norm
      (fun j => (q j).contribution_integrable c l.continuous b (R j)) u]
  exact tsum_congr fun j => ((q j).contribution_integral c l.continuous b (z j)).symm

end QINilpotent.PaperII.Crossing.Sheet
