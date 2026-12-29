module

public import QINilpotent.PaperII.PlaneLaw.Separate

/-! The derivative plane is constant almost everywhere on a good leaf. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneTest
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MatrixGroup Variation Adapted Orbit
open scoped Submodule

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {R S B : Submodule ℝ V} {d : ℕ}
    {L : E →L[ℝ] V} {P A C : V →L[ℝ] V}
variable {W : Submodule ℝ (Form V d)} {α : Form V d}
variable {f : E → V} {k : ℝ≥0} {β : Form V d}
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    {χ : E → ℝ} {v : Fin (d+1) → E} {x : E}
variable {ε : ℝ} {D : Set E}
variable [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]
    [MeasurableSpace V] [BorelSpace V] {K : Set (V →L[ℝ] V)}

omit [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]
    [MeasurableSpace V] [BorelSpace V] in
theorem Chart.constant {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] {F : U → V →L[ℝ] V} (h : Chart J R B P F)
    (j : ClosedGroup J) (l : LipschitzWith k f) (s : ∀ᵐ z ∂μ, plane f z ∈ orbit J R)
    (m : Submodule.span ℝ (axes J B R) = R) (n : finrank ℝ R = finrank ℝ B + 1)
    (r : finrank ℝ E = finrank ℝ R) (u : ApproximatesCoordinates μ f) :
    ∃ S ∈ orbit J R, ∀ᵐ z ∂μ, plane f z = S := by
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  have q (K : Set (V →L[ℝ] V)) (b : MeasurableSet K) :
      ∃ c : ℝ, ∀ᵐ z ∂μ, (entry f ⁻¹' K).indicator (1 : E → ℝ) z = c := by
    refine constant_of_rows (d := finrank ℝ B) (by omega) u l
      (LocalWeights.restrict OrbitForms.one (b.preimage (measurable_entry f))) ?_
    exact fun α => (Chart.tested_iff l).mp (h.all j l s m n α) K b
  obtain ⟨S,t⟩ := separate q
  obtain ⟨x,a,c⟩ := (t.and s).exists
  exact ⟨S,a ▸ c,t⟩

end QINilpotent.PaperII.PlaneTest
