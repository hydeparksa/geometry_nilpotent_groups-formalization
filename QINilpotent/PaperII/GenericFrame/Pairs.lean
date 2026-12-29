module

public import QINilpotent.PaperII.GenericFrame.Graph

/-! Apply analytic continuation and Fubini to pairs of frames.
One generic projection then detects the relation for almost every
pair. This avoids choosing finitely many separating projections. -/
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
variable {D F : R →L[ℝ] S} {X : Submodule ℝ (R →L[ℝ] S)}

theorem compare_one (j : ClosedGroup J) (a : Measurable l)
    (t : ∀ᵐ z ∂μ, Visible J R (l z)) (n : finrank ℝ E = finrank ℝ R) (u : Visible J R L)
    (S : Submodule ℝ V) :
    ∀ᶠ A in generic J, ∀ᵐ z ∂μ, Related J (joint R S) L (l z) ↔
      name R S A (l z) = name R S A L := by
  filter_upwards [transverse j u n,transverse_ae j a t n,
    compare (μ := μ) (l := fun _ => L) j (joint R S) measurable_const a] with A p q r
  filter_upwards [q,r] with z b e
  exact e.symm.trans (iff_name p b)

theorem compare_pairs (j : ClosedGroup J) (a : Measurable l)
    (t : ∀ᵐ z ∂μ, Visible J R (l z)) (n : finrank ℝ E = finrank ℝ R)
    (S : Submodule ℝ V) :
    ∀ᶠ A in generic J, ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, Related J (joint R S) (l x) (l y) ↔
      name R S A (l y) = name R S A (l x) := by
  have b := compare (μ := μ.prod μ) j (joint R S) (a.comp measurable_fst) (a.comp measurable_snd)
  filter_upwards [transverse_ae j a t n,b] with A q r
  filter_upwards [q,Measure.ae_ae_of_ae_prod r] with x p m
  filter_upwards [q,m] with y u e
  exact e.symm.trans (iff_name p u)

omit [SFinite μ] in
theorem positive [NeZero μ] {I : Type*} {f : Z → I} {s : Set I}
    (c : s.Countable) (b : ∀ᵐ z ∂μ, f z ∈ s) :
    ∃ i, ∃ᶠ z in ae μ, f z = i := by
  by_contra! h
  have : Countable s := c
  have n : ∀ᵐ z ∂μ, ∀ i : s, f z ≠ i.val := ae_all_iff.mpr fun i => h i.val
  obtain ⟨z,m,t⟩ := (b.and n).exists
  exact t ⟨f z,m⟩ rfl

omit [FiniteDimensional ℝ E] [SFinite μ] in
theorem frequent_class [NeZero μ] (a : ∀ᵐ z ∂μ, Visible J R (l z))
    (p : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, Related J (joint R S) (l x) (l y) ↔
      name R S A (l y) = name R S A (l x))
    (b : ∃ Z : Set (R →L[ℝ] S), Z.Countable ∧ ∀ᵐ z ∂μ, name R S A (l z) ∈ Z) :
    ∃ L, Visible J R L ∧ ∃ᶠ z in ae μ, Related J (joint R S) L (l z) := by
  obtain ⟨_,c,h⟩ := b
  obtain ⟨D,s⟩ := positive c h
  obtain ⟨x,e,t,m⟩ := (s.and_eventually (a.and p)).exists
  refine ⟨l x,t,?_⟩
  exact (s.and_eventually m).mono fun _ q => q.2.mpr (q.1.trans e.symm)

end QINilpotent.PaperII.GenericFrame
