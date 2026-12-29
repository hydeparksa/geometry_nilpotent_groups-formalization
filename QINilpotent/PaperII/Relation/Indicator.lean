module

public import QINilpotent.PaperII.Relation.Projection

/-! Compute a measurable assignment indicator from the image
of a single non-zero vector in the source summand. -/
@[expose] public section
namespace QINilpotent.PaperII.Relation
open Module Filter Topology Set Metric Weak Forms MeasureTheory NNReal
open MeasureTheory.Measure (IsHaarMeasure)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {ξ η ζ : V →L[ℝ] ℝ} {C : Form V 2 →L[ℝ] ℂ}
    {A : V →ₗ[ℝ] V} {J K : V →L[ℝ] V} {a : G → ℂ}
    {P : L →L[ℝ] L} {b χ : G → ℝ} {x y : G}
    {E F W : Submodule ℝ V} {v w : V} {s : Set (Submodule ℝ V)}
    [LocallyCompactSpace G] [IsIsometricSMul G G] {B : G ≃ G} {k l : ℝ≥0}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] {S : G → Prop}
open Assignment
variable {ι : Type*} [Finite ι] {R : ι → Submodule ℝ V} {j d : ι}

noncomputable def indicator (H : Stratified e D i c) (B : G ≃ G) (v : V)
    (F : Submodule ℝ V) (x : G) := flag F (block H (pansu e D B x) v)

omit [FiniteDimensional ℝ V] in
theorem flag_bound (F : Submodule ℝ V) (v : V) : ‖flag F v‖ ≤ 1 := by
  by_cases h : v ∈ F <;> simp [flag,h]

omit [Finite ι] in
theorem indicator_local (H : Stratified e D i c) (hf : LipschitzWith k B) (v : V)
    (F : Submodule ℝ V) : LocalField μ (indicator H B v F) := by
  classical
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  let f (P : L →L[ℝ] L) := block H P v
  have t : Continuous f := by unfold f block; fun_prop
  have m : Measurable (flag F) :=
    Measurable.ite F.isClosed_of_finiteDimensional.measurableSet measurable_const measurable_const
  have u := (H.pansu_field μ hf.locallyLipschitz).postcomp t
  exact ⟨(m.comp_aemeasurable u.measurable.aemeasurable).aestronglyMeasurable,
    fun _ _ => ⟨1,fun _ _ => flag_bound _ _⟩⟩

omit [Finite ι] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem indicator_eval (r : Decomposition H.horizontal R) (hf : LipschitzWith k B)
    (hi : LipschitzWith l B.symm) (hv : v ∈ R j) (nv : v ≠ 0)
    (m : blockAt H.horizontal B x A) (d : ι) :
    indicator H B v (R d) x ≠ 0 ↔ (R j).map A = R d := by
  let b := LinearEquiv.ofBijective A (H.block_equiv hf hi m).1
  have t := flag_correct r hv nv (b := b) (blockAt.mem_fullGroup m hf hi) d
  change flag _ ((block H (pansu e D B x)).toLinearMap v) ≠ 0 ↔ _
  rw [(compatible hf.locallyLipschitz m).1]
  exact t

end QINilpotent.PaperII.Relation
