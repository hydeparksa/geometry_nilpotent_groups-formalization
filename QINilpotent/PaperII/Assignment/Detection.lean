module

public import QINilpotent.PaperII.Assignment.Recognition
public import QINilpotent.PaperII.Assignment.Indicator
public import QINilpotent.PaperII.Automorphisms.Bounds

/-! Apply the target divergence identity to a cycle and a form which read off
an assignment. Positivity of the density preserves its non-zero set. -/
@[expose] public section
namespace QINilpotent.PaperII.Assignment
open Module Filter Topology Set Metric MeasureTheory Measure NNReal
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {E R : Submodule ℝ V}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {S : G → Prop} {B : G ≃ G} {K J : ℝ≥0}
    {s : Set (Submodule ℝ V)}

open Forms Variation

def detects (R E : Submodule ℝ V) (v : V) : Prop :=
  ∃ (n q : ℕ) (C : Chain L (n+1)) (α : Form L n),
    Cycle e C ∧ Closed e α ∧ chainWeight e D (q+1) C ∧ formWeight e D q α ∧
    ∀ a A, Realises H a A → ∃ r : ℝ, b H (push A C) α = r • v ∧
      (r ≠ 0 ↔ R.map a.toLinearMap = E)

theorem detected (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (test : ∀ v ∈ E, v ≠ 0 → detects H R E v) :
    invariantAlong H.horizontal μ E (assigned H.horizontal B E R) := by
  obtain ⟨w,hw,closed⟩ := red_closed H μ hf hi
  apply indicator_invariant
  intro v hv hn
  obtain ⟨n,q,C,α,hC,hα,wC,wα,t⟩ := test v hv hn
  obtain ⟨loc,div⟩ := closed C α hC hα wC wα
  refine ⟨_,loc,div,?_⟩
  filter_upwards [(inverse_quasi D μ hf hi).ae (H.ae_block μ hf)] with y hy
  obtain ⟨b,hb⟩ := hy
  let a := LinearEquiv.ofBijective b (H.block_equiv hf hi hb).1
  obtain ⟨r,eq,nz⟩ := t a _ (block_realises H hf hi hb)
  refine ⟨w y * r,by rw [targetField,eq,smul_smul],?_⟩
  rw [mul_ne_zero_iff, and_iff_right (hw.pos y).ne',nz]
  exact ⟨fun h => ⟨a,hb,h⟩,by
    rintro ⟨d,hd,h⟩
    change R.map b = E
    rwa [hb.unique hd]⟩

theorem recognise_of_tests (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (fin : s.Finite)
    (cover : ∀ a ∈ fullGroup H.horizontal, ∃ R ∈ s, R.map a.toLinearMap = E)
    (test : ∀ R ∈ s, ∀ v ∈ E, v ≠ 0 → detects H R E v) :
    ∃ R ∈ s, constantAssignment H.horizontal μ B R E :=
  recognise H hf hi fin cover fun R hr => detected H hf hi (test R hr)

end QINilpotent.PaperII.Assignment
