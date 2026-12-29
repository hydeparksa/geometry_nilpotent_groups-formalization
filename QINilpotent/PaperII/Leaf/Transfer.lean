module

public import QINilpotent.PaperII.Leaf.Image

/-! Transfer the vanishing of the image measure of a boundary
to a coefficient depending on its image tangent. The signed density
may vanish on some or all of a face. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] {f g : E → W} {k l : ℝ≥0}
    {ι : Type*} [Fintype ι] [Nonempty ι] {F : ι → E → W}
    {U : ι → Set E} {a : ι → E → ℝ} {M : ℝ}
    {c : ι → E → ℝ} {ν : Measure E} {Φ : Submodule ℝ W → ℝ}

def Good (f : E → W) (u : E → ℝ) (Φ : Submodule ℝ W → ℝ) (x : E) :=
  DifferentiableAt ℝ f x ∧ Function.Injective (fderiv ℝ f x) ∧ u x = Φ (plane f x)

theorem transfer (ac : ν ≪ μ) (hf : ∀ i, ∃ k, LipschitzWith k (F i))
    (mc : ∀ i, Measurable (c i)) (ic : ∀ i, Integrable (c i) ν)
    (ma : ∀ i, Measurable (a i)) (bd : ∀ i x, ‖a i x‖ ≤ M)
    (g : ∀ i, ∀ᵐ x ∂ν, c i x ≠ 0 → Good (F i) (a i) Φ x)
    (z : ∀ j, (∑ i, ∫ x, test j (F i x) * c i x ∂ν) = 0) :
    (∑ i, ∫ x, a i x * c i x ∂ν) = 0 := by
  have good (i : ι) : ∃ t : Set E, MeasurableSet t ∧
      (∀ x ∈ t, Good (F i) (a i) Φ x) ∧ ∀ᵐ x ∂ν, c i x ≠ 0 → x ∈ t := by
    obtain ⟨N,sub,m,n⟩ := exists_measurable_superset_of_null (ae_iff.mp (g i))
    refine ⟨Nᶜ ∩ {x | c i x ≠ 0},m.compl.inter ((mc i) (measurableSet_singleton 0).compl),
      fun x hx => ?_,?_⟩
    · by_contra ng
      exact hx.1 (sub (fun u => ng (u hx.2)))
    exact (ae_iff.mpr (measure_mono_null (fun x hx =>
      by by_contra h; exact hx (fun u => ⟨h,u⟩)) n))
  choose U mu gU sU using good
  obtain ⟨b,mb,bnd,eq⟩ := factor (μ := μ) hf mu
    (fun i x h => (gU i x h).1) (fun i x h => (gU i x h).2.1) ma bd
    (fun i x h j y k t => by rw [(gU i x h).2.2,(gU j y k).2.2,t])
  refine Eq.trans ?_ (borel_tests (fun i => (hf i).choose_spec.continuous.measurable)
    mc ic z mb bnd)
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [sU i,(eq i).filter_mono ac.ae_le] with x hx ex
  by_cases n : c i x = 0
  · simp [n]
  rw [ex (hx n)]

end QINilpotent.PaperII.Leaf
