module

public import QINilpotent.PaperII.Fibres.Pullback
public import Mathlib.MeasureTheory.Measure.Support

/-! For closed embeddings, equality on smooth tests implies equality
of the supports even with a signed density. We use only one inclusion. -/
@[expose] public section
namespace QINilpotent.PaperII.Flow
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff

variable {G N M : Type*} [MetricSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {μ : Measure G} [InnerRegular μ]
    [Group N] [MetricSpace N] [NormedAddCommGroup M] [NormedSpace ℝ M]
    [FiniteDimensional ℝ M] {d : ExpChart N M}
    {f g : G → N} {ρ : G → ℝ}

theorem transfer (d : ExpChart N M) (a : IsClosedEmbedding f) (b : IsClosedEmbedding g)
    (l : LocallyIntegrable ρ μ) (k : ∀ᵐ x ∂μ, ρ x ≠ 0)
    (t : ∀ φ : N → ℝ, Weak.smooth d φ → HasCompactSupport φ →
      (∫ x, φ (g x) * ρ x ∂μ) = ∫ x, φ (f x) * ρ x ∂μ) :
    MapsTo g μ.support (f '' μ.support) := by
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  let T := f '' μ.support
  have c : IsClosed T := a.isClosedMap _ Measure.isClosed_support
  have z : Fibres.Vanishes d μ g ρ Tᶜ := by
    intro φ
    rw [t _ (test_smooth φ) (test_compact φ)]
    apply integral_eq_zero_of_ae
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    have q : φ.val (f x) = 0 := by
      by_contra n
      exact test_support φ (subset_tsupport _ n) (mem_image_of_mem f hx)
    simp [q]
  have v := z.pullback b.continuous (fun φ => l.integrable_smul_left_of_hasCompactSupport
    ((test_cont φ).comp b.continuous) ((test_compact φ).comp_isClosedEmbedding b))
    l c.isOpen_compl (c.isOpen_compl.measurableSet.preimage b.continuous.measurable)
    (mapsTo_preimage g Tᶜ) (Eventually.of_forall (mem_univ : ∀ x : G, x ∈ univ))
    (fun _ _ _ _ eq => b.injective eq)
  apply Measure.support_subset_of_isClosed (c.preimage b.continuous)
  filter_upwards [v,k] with x hx nx
  exact of_not_not fun u => nx (hx u)

end QINilpotent.PaperII.Flow
