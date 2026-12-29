module

public import QINilpotent.PaperI.PolynomialMoments.Product

/-! Basis tests for the polynomial moment convention. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : Ω → E} {h : Ω → F} {p : ℝ≥0∞}
variable [NormedSpace ℝ E] [NormedSpace ℝ F]
namespace PolyMoments
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem sum {ι : Type*} (s : Finset ι) {x : ι → Ω → E}
    (h : ∀ i ∈ s, PolyMoments μ (x i)) :
    PolyMoments μ (fun ω => ∑ i ∈ s, x i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact .add (h j (Finset.mem_insert_self _ _)) (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

theorem coordinates (h : ∀ l : Dual ℝ E, PolyMoments μ (fun ω => l (f ω))) :
    PolyMoments μ f := by
  let b := finBasis ℝ E
  let x (j : Fin (finrank ℝ E)) (ω : Ω) := b.coord j (f ω) • b j
  have hh (j) : PolyMoments μ (x j) := (h (b.coord j)).smul (.const _)
  have he (ω : Ω) : ∑ j, x j ω = f ω := b.sum_repr _
  simpa only [he] using sum Finset.univ (fun j _ => hh j)

theorem rows (p : Values E (Hilbert μ)) :
    PolyMoments μ (rep p) ↔ ∀ l, PolyMoments μ ⇑(p l) :=
  ⟨fun h l => (h.linear l).congr (rep_real p l).symm,
    fun h => coordinates fun l => (h l).congr (rep_real p l)⟩

theorem fluctuation {p : Values E (Hilbert μ)} (h : PolyMoments μ (rep p)) :
    PolyMoments μ (rep (fluct p)) := by
  have hh := (rep_real p).sub (ones_real (μ := μ) (mean μ p))
  exact (h.sub (.const _)).congr ((rep_real (fluct p)).unique hh).symm

end PolyMoments

end QINilpotent.PaperI.Scaling
