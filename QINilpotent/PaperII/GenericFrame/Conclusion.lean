module

public import QINilpotent.PaperII.GenericFrame.Class

/-! For almost every frame on a single leaf the projected graph is
the same, simultaneously for the combined rank tests at every group
element. Where the reference frame is transverse this gives a linear
identity on the derivative. -/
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

theorem Family.constant (h : Family μ J X f) (p : PolarGroup J) (j : ClosedGroup J)
    (b : LipschitzWith k f) (t : ∀ i, GraphLabel.Kernel X (u i))
    (c : ApproximatesCoordinates μ f) :
    ∃ L : E →L[ℝ] V, Visible J R L ∧ ∀ᵐ z ∂μ, Related J (joint R S) L (fderiv ℝ f z) := by
  obtain ⟨L,r,m⟩ := h.frequent p j b t
  have n : d < finrank ℝ E := by rw [h.dim,finrank_eq_card_basis u,Fintype.card_fin]; omega
  have w := bounded J R S L f
  have law := OrbitForms.complete b w p (R := R) (d := d)
    (h.carries.mono fun _ a _ => a)
    (FormSpan.dense_tests (dense (h.weight p j b t r)) (fun _ q => q))
  obtain ⟨a,e⟩ := Leaf.constant_of_rows n c b w law
  obtain ⟨x,g,s⟩ := (m.and_eventually e).exists
  have y : a = 1 := s.symm.trans (Set.indicator_of_mem
    (show x ∈ {z | Related J (joint R S) L (fderiv ℝ f z)} from g) _)
  refine ⟨L,r,?_⟩
  filter_upwards [e] with z v
  by_contra l
  have o : flag J R S L f z = 0 := Set.indicator_of_notMem
    (show z ∉ {x | Related J (joint R S) L (fderiv ℝ f x)} from l) _
  exact zero_ne_one (o.symm.trans (v.trans y))

theorem Family.graph (h : Family μ J X f) (p : PolarGroup J) (j : ClosedGroup J)
    (b : LipschitzWith k f) (t : ∀ i, GraphLabel.Kernel X (u i))
    (c : ApproximatesCoordinates μ f) :
    ∃ L : E →L[ℝ] V, Visible J R L ∧ ∀ A ∈ MatrixGroup.principal J, Transverse R A L →
      ∀ᵐ z ∂μ, Lies (name R S A L) A (fderiv ℝ f z) := by
  obtain ⟨L,r,w⟩ := h.constant p j b t c
  exact ⟨L,r,fun A a q => w.mono fun _ e => (implies q (q.lies S)).mp (e A a)⟩

end QINilpotent.PaperII.GenericFrame
