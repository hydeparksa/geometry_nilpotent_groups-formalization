module

public import QINilpotent.PaperII.FlagVolume.Finite
public import QINilpotent.PaperII.Assignment.Detection

/-! A finite union of non-zero events for divergence-free fields
parallel to a given direction is invariant along that direction. -/
@[expose] public section
namespace QINilpotent.PaperII.FlagVolume
open Module Filter Topology Set Metric Variation Adapted Forms Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {K P Q : Submodule ℝ L} {x y z : L} {α : Form L n} {q : ℕ}
    {v : V} {u : Basis (Fin (n+1)) ℝ P} {d : Fin (n+1) → ℕ}
    [FiniteDimensional ℝ V] {E F : Submodule ℝ V}
    {a' : V ≃ₗ[ℝ] V} {U : L →L[ℝ] L} {C : Chain L (n+1)}
open MeasureTheory Measure NNReal Assignment Weak
variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {S : G → Prop} {B : G ≃ G} {k l : ℝ≥0} {s : Set (Submodule ℝ V)}

omit [IsIsometricSMul G G] in
theorem union_flow (H : Stratified e D i c) (ne : v ≠ 0)
    {ι : Type*} [Finite ι] (W : ι → G → V)
    (div : ∀ j, LocalField μ (W j) ∧ divFree μ e i (W j))
    (h : ∀ᵐ y ∂μ, (∀ j, ∃ r : ℝ, W j y = r • v) ∧ (S y ↔ ∃ j, W j y ≠ 0)) :
    ∀ᵐ y ∂μ, ∀ᵐ t : ℝ, S y → S (y * H.horizontal.lift (t • v)) := by
  have inv (j : ι) : ∀ᵐ y ∂μ, ∀ᵐ t : ℝ,
      W j y ≠ 0 → W j (y * H.horizontal.lift (t • v)) ≠ 0 := by
    refine indicator_flow H (S := fun y => W j y ≠ 0) ne (div j).1 (div j).2 ?_
    filter_upwards [h] with y hy
    obtain ⟨r,eq⟩ := hy.1 j
    exact ⟨r,eq,by simp [eq,ne]⟩
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_right e D μ H.smooth
  have ml : Measurable (fun t : ℝ => H.horizontal.lift (t • v)) := by
    change Measurable (fun t : ℝ => e.exp (i (t • v)))
    simp only [map_smul]
    exact (e.exp.continuous.comp (continuous_id.smul continuous_const)).measurable
  filter_upwards [h,parallel_ae ml h,ae_all_iff.mpr inv] with y hy h' ht
  filter_upwards [h',ae_all_iff.mpr ht] with t he hinv
  intro sy
  obtain ⟨j,hj⟩ := hy.2.mp sy
  exact he.2.mpr ⟨j,hinv j hj⟩

end QINilpotent.PaperII.FlagVolume
