module

public import QINilpotent.PaperII.Fibres.Restriction
public import QINilpotent.PaperII.Fibres.Compact

/-! A test identity on the target detects the original signed density
at points whose fibre in the chosen source neighbourhood is a singleton. -/
@[expose] public section
namespace QINilpotent.PaperII.Fibres
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible

variable {A G L : Type*} [MetricSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] {μ : Measure A} [InnerRegular μ]
    [Group G] [MetricSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {f : A → G} {r : A → ℝ} {S U : Set A} {W : Set G}

theorem Vanishes.pullback (h : Vanishes e μ f r W) (cf : Continuous f)
    (t : ∀ φ : Test e W, Integrable (fun x => φ.val (f x) * r x) μ)
    (a : LocallyIntegrable r μ) (o : IsOpen W)
    (m : MeasurableSet S) (k : MapsTo f S W) (u : ∀ᵐ x ∂μ, x ∈ U)
    (p : ∀ x ∈ S, ∀ y ∈ U, f y = f x → y = x) :
    ∀ᵐ x ∂μ, x ∈ S → r x = 0 := by
  apply compact_zero m a
  intro K b cp
  have eq : K =ᵐ[μ] f ⁻¹' (f '' K) := by
    filter_upwards [u] with y hy
    refine ⟨fun m => mem_image_of_mem f m,?_⟩
    rintro ⟨x,v,z⟩
    exact (p x (b v) y hy z.symm).symm ▸ v
  rw [setIntegral_congr_set eq]
  exact h.compact cf.measurable t o (cp.image cf) (image_subset_iff.mpr (fun _ hx => k (b hx)))

omit [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [MeasurableSpace G]
  [BorelSpace G] [Group G] in
theorem closed_bound (cf : Continuous f) (U : Set A) (C : ℝ) :
    IsClosed {x | ∀ y ∈ U, dist y x ≤ C * dist (f y) (f x)} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_le (continuous_const.dist continuous_id)
      (continuous_const.mul (continuous_const.dist cf))

theorem Vanishes.centred (h : Vanishes e μ f r W) (cf : Continuous f)
    (t : ∀ φ : Test e W, Integrable (fun x => φ.val (f x) * r x) μ)
    (a : LocallyIntegrable r μ) (o : IsOpen W) (u : ∀ᵐ x ∂μ, x ∈ U) :
    ∀ᵐ x ∂μ, f x ∈ W → (∃ C : ℝ, ∀ y ∈ U, dist y x ≤ C * dist (f y) (f x)) → r x = 0 := by
  have z (n : ℕ) := h.pullback cf t a o
    ((o.measurableSet.preimage cf.measurable).inter (closed_bound cf U n).measurableSet)
    (fun _ hx => hx.1) u (by
      intro x hx y hy d
      have j := hx.2 y hy
      rw [d,dist_self,mul_zero] at j
      exact dist_le_zero.mp j)
  filter_upwards [ae_all_iff.mpr z] with x hx
  rintro hxw ⟨C,b⟩
  obtain ⟨n,l⟩ := exists_nat_ge C
  exact hx n ⟨hxw,fun y hy => (b y hy).trans (mul_le_mul_of_nonneg_right l dist_nonneg)⟩

end QINilpotent.PaperII.Fibres
