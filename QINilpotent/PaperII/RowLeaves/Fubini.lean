module

public import QINilpotent.PaperII.RowLeaves.Translate

/-! Restrict ambient almost-everywhere information using the right
translations of Haar measure. This works without coordinates on
the leaf space or any measurability of a choice of blocks. -/
@[expose] public section
namespace QINilpotent.PaperII.RowLeaves
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow
open QINilpotent.PaperII.Planes Variation MatrixGroup Orbit RowCriterion Retract Adapted Roots

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G} {k l : ℝ≥0} {g h : G} {z : H.horizontal.H E}
    {a : V →ₗ[ℝ] V} {f : G → G}
    {Z' : Type*} [AddCommGroup Z'] [Module ℝ Z'] {d : Loss.System (fullGroup H.horizontal) T Z'}

omit [FiniteDimensional ℝ V] [IsIsometricSMul G G] in
theorem slice (H : Stratified e D i c) (E : Submodule ℝ V)
    {P : G → Prop} (hp : ∀ᵐ x ∂vol, P x) :
    ∀ᵐ g ∂vol, ∀ᵐ z ∂(haar : Measure (H.horizontal.H E)), P (g * z.val) := by
  let f (z : G × H.horizontal.H E) := z.1 * z.2.val
  have cf : Continuous f := continuous_fst.mul (continuous_subtypeVal.comp continuous_snd)
  have pres : QuasiMeasurePreserving f (vol.prod haar) vol :=
    .prod_of_left cf.measurable.aemeasurable (Eventually.of_forall fun t =>
      quasiMeasurePreserving_mul_right vol t.val)
  exact ae_ae_of_ae_prod (pres.ae hp)

def Good (H : Stratified e D i c) (E : Submodule ℝ V) (B : G ≃ G) (g : G) :=
  ∃ F, Parallel (H.leaf E) H haar (translated (H := H) E B g) F

def AllRows (H : Stratified e D i c) (d : Loss.System (fullGroup H.horizontal) T Z') :=
  ∀ a : d.indices, d.part a.val ≠ ⊥ → Pass d (H.leaf (d.row 0)) haar a

theorem good_leaves (vol : Measure G) [IsHaarMeasure vol]
    (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm) (rows : AllRows H d)
    (o : (fun A => push A (d.row 0)) '' operators (fullGroup H.horizontal) =
      orbit (MatrixGroup.K (fullGroup H.horizontal)) (d.row 0)) :
    ∀ᵐ g ∂vol, Good H (d.row 0) B g := by
  obtain ⟨π,t⟩ := retraction (H := H) (E := d.row 0)
    (projection_limit d.exposed d.torus.toCommuting)
  filter_upwards [slice H (d.row 0) (H.ae_block vol hf)] with g m
  obtain ⟨u,v⟩ := bounds (H := H) (d.row 0) g hf hi
  refine Generic.on_embedding (d := d) u v t d.closed le_rfl rows ?_
  filter_upwards [m] with z hz
  obtain ⟨a,b⟩ := hz
  let r := LinearEquiv.ofBijective a (H.block_equiv hf hi b).1
  have s := blockAt.mem_fullGroup (a := r) b hf hi
  rw [← o,image_plane hf b]
  exact ⟨operator r,mem_operators.mpr s,rfl⟩

end QINilpotent.PaperII.RowLeaves
