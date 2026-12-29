module

public import QINilpotent.PaperII.GenericFrame.Combined

/-! Generic projections can be chosen for a measurable family of
frames or pairs of frames. The test for a pair is closed in its two
frame variables. -/
@[expose] public section
namespace QINilpotent.PaperII.GenericFrame
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open LocalWeights OrbitForms
open MatrixGroup Variation Adapted Orbit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {A B : V →L[ℝ] V} {a : V ≃ₗ[ℝ] V}
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {L M : E →L[ℝ] V} {P : V →L[ℝ] W} {R S : Submodule ℝ V}
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
    {l m : Z → E →L[ℝ] V}

theorem pull_two {Y U : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [TopologicalSpace U] [MeasurableSpace U] [OpensMeasurableSpace (Y × U)]
    (T : Y → U → Prop) {f : Z → Y} {g : Z → U}
    (c : IsClosed {y : Y × U | T y.1 y.2}) (a : Measurable f) (b : Measurable g) :
    MeasurableSet {z | T (f z) (g z)} := c.measurableSet.preimage (a.prodMk b)

theorem pull_three {Y U : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [TopologicalSpace U] [MeasurableSpace U] [OpensMeasurableSpace (Y × U × U)]
    (T : Y → U → U → Prop) {f : Z → Y} {g h : Z → U}
    (c : IsClosed {y : Y × U × U | T y.1 y.2.1 y.2.2})
    (a : Measurable f) (b : Measurable g) (d : Measurable h) :
    MeasurableSet {z | T (f z) (g z) (h z)} := c.measurableSet.preimage (a.prodMk (b.prodMk d))

omit [FiniteDimensional ℝ W] in
theorem related_meas (J : Subgroup (V ≃ₗ[ℝ] V)) (P : V →L[ℝ] W)
    (a : Measurable l) (b : Measurable m) :
    MeasurableSet {z | Related J P (l z) (m z)} :=
  pull_two (Related J P) (closed_related (E := E) J P) a b

omit [FiniteDimensional ℝ W] in
theorem compatible_meas (P : V →L[ℝ] W) {k : Z → V →L[ℝ] V}
    (c : Measurable k) (a : Measurable l) (b : Measurable m) :
    MeasurableSet {z | Compatible P (k z) (l z) (m z)} :=
  pull_three (Compatible P) (closed (Y := (V →L[ℝ] V) × ((E →L[ℝ] V) × (E →L[ℝ] V))) P continuous_fst
    (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd))
    c a b

theorem compare (j : ClosedGroup J) (P : V →L[ℝ] W)
    (a : Measurable l) (b : Measurable m) :
    ∀ᶠ A in generic J, ∀ᵐ z ∂μ, Compatible P A (l z) (m z) ↔ Related J P (l z) (m z) := by
  refine exchange ?_ (Eventually.of_forall fun _ => decide_at j P _ _)
  exact MeasurableSet.iff (compatible_meas P measurable_snd
    (a.comp measurable_fst) (b.comp measurable_fst))
    (related_meas J P (a.comp measurable_fst) (b.comp measurable_fst))

def Transverse (R : Submodule ℝ V) (A : V →L[ℝ] V) (L : E →L[ℝ] V) :=
  Function.Bijective (R.orthogonalProjectionOnto.comp (A.comp L))

theorem transverse (j : ClosedGroup J) (t : Visible J R L) (n : finrank ℝ E = finrank ℝ R) :
    ∀ᶠ A in generic J, Transverse R A L := by
  filter_upwards [visible j t] with A a
  exact ⟨a,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (R.orthogonalProjectionOnto.comp (A.comp L)).toLinearMap) n).mp a⟩

theorem injective_meas (R : Submodule ℝ V) {k : Z → V →L[ℝ] V}
    (a : Measurable l) (c : Measurable k) :
    MeasurableSet {z | Function.Injective (R.orthogonalProjectionOnto.comp ((k z).comp (l z)))} := by
  have b : Continuous (fun p : (E →L[ℝ] V) × (V →L[ℝ] V) =>
      R.orthogonalProjectionOnto.comp (p.2.comp p.1)) :=
    continuous_const.clm_comp (continuous_snd.clm_comp continuous_fst)
  have r := pull_two (fun (l : E →L[ℝ] V) (k : V →L[ℝ] V) =>
    ¬Function.Injective (R.orthogonalProjectionOnto.comp (k.comp l)))
    (ContinuousLinearMap.isOpen_injective.preimage b).isClosed_compl a c
  simpa only [Set.compl_ofPred,not_not] using r.compl

theorem transverse_ae (j : ClosedGroup J) (a : Measurable l)
    (t : ∀ᵐ z ∂μ, Visible J R (l z)) (n : finrank ℝ E = finrank ℝ R) :
    ∀ᶠ A in generic J, ∀ᵐ z ∂μ, Transverse R A (l z) := by
  have s : ∀ᶠ A in generic J, ∀ᵐ z ∂μ,
      Function.Injective (R.orthogonalProjectionOnto.comp (A.comp (l z))) :=
    exchange (p := fun z A => Function.Injective (R.orthogonalProjectionOnto.comp (A.comp (l z))))
      (injective_meas R (a.comp measurable_fst) measurable_snd) (t.mono fun _ h => visible j h)
  filter_upwards [s] with A h
  filter_upwards [h] with z u
  exact ⟨u,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (R.orthogonalProjectionOnto.comp (A.comp (l z))).toLinearMap) n).mp u⟩

end QINilpotent.PaperII.GenericFrame
