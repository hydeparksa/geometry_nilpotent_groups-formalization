module

public import QINilpotent.PaperII.GenericFrame.Projected

/-! Select a recurrent class on a single leaf. For each generic
projection its indicator is the test of one graph. -/
@[expose] public section
namespace QINilpotent.PaperII.GenericFrame
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open LocalWeights OrbitForms
open MatrixGroup Variation Adapted Orbit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {A B : V →L[ℝ] V} {a : V ≃ₗ[ℝ] V}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L M : E →L[ℝ] V} {R S : Submodule ℝ V}
variable {D F : R →L[ℝ] S} {X : Submodule ℝ (R →L[ℝ] S)}
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    {f : E → V} {k : ℝ≥0} {d : ℕ} {u : Basis (Fin (d+1)) ℝ R}

noncomputable def flag (J : Subgroup (V ≃ₗ[ℝ] V)) (R S : Submodule ℝ V)
    (L : E →L[ℝ] V) (f : E → V) : E → ℝ :=
  {z | Related J (joint R S) L (fderiv ℝ f z)}.indicator 1

theorem bounded (J : Subgroup (V ≃ₗ[ℝ] V)) (R S : Submodule ℝ V)
    (L : E →L[ℝ] V) (f : E → V) : Bounded (flag J R S L f) := by
  have t := related_meas J (joint R S) (measurable_const (a := L)) (measurable_fderiv ℝ f)
  exact LocalWeights.restrict one t

theorem Family.frequent (h : Family μ J X f) (p : PolarGroup J) (j : ClosedGroup J)
    (b : LipschitzWith k f) (t : ∀ i, GraphLabel.Kernel X (u i)) :
    ∃ L, Visible J R L ∧ ∃ᶠ z in ae μ, Related J (joint R S) L (fderiv ℝ f z) := by
  have v := h.visible p
  have n : finrank ℝ E = d+1 := by rw [h.dim,finrank_eq_card_basis u,Fintype.card_fin]
  obtain ⟨A,a,r⟩ := ((h.valid p j b).and
    (compare_pairs j (measurable_fderiv ℝ f) v h.dim S)).exists
  obtain ⟨Z,c,m⟩ := a.countable (lip b A R) (lip b A S) n t
  refine frequent_class v r ⟨Z,c,?_⟩
  filter_upwards [m,label b A R S] with z q e
  rwa [← e]

theorem Family.weight (h : Family μ J X f) (p : PolarGroup J) (j : ClosedGroup J)
    (b : LipschitzWith k f) (t : ∀ i, GraphLabel.Kernel X (u i)) (r : Visible J R L) :
    ∀ᶠ A in generic J, ∀ β : Form R d,
      β.compContinuousLinearMap (R.orthogonalProjectionOnto.comp A) ∈
        OrbitForms.closed μ b (bounded J R S L f) d := by
  have n : finrank ℝ E = d+1 := by rw [h.dim,finrank_eq_card_basis u,Fintype.card_fin]
  filter_upwards [h.valid p j b,compare_one j (measurable_fderiv ℝ f) (h.visible p)
    h.dim r S] with A a m
  have y := a.singleton (lip b A R) (lip b A S) n t (name R S A L)
  intro β
  rw [mem_closed]
  intro χ q c v
  refine Eq.trans (integral_congr_ae ?_) (y β χ q c v)
  filter_upwards [m,b.ae_differentiableAt,label b A R S] with z e s w
  have he : flag J R S L f z =
      {y | GraphLabel.label (project R A f) (project S A f) y = name R S A L}.indicator
        (1 : E → ℝ) z := by
    unfold flag
    simp only [Set.indicator,mem_ofPred_eq]
    split_ifs with a b b
    · rfl
    · exact (b (w.trans (e.mp a))).elim
    · exact (a (e.mpr (w.symm.trans b))).elim
    · rfl
  rw [he,eq s]
  rfl

end QINilpotent.PaperII.GenericFrame
