module

public import QINilpotent.PaperI.VelocityLimits.Chain

/-! Recover vector-valued derivatives from their scalar tests. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → Ω → E} {h : ℝ → Ω → F} {a b v w : Ω → E} {d u : Ω → F}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ E] {A : E → F}

theorem HasMoments.coordinates (h : ∀ l : Dual ℝ E, HasMoments μ (fun ω => l (a ω))) :
    HasMoments μ a := by
  let b := finBasis ℝ E
  let f (j : Fin (finrank ℝ E)) (ω : Ω) := b.coord j (a ω) • b j
  have hh (s : Finset (Fin (finrank ℝ E))) : HasMoments μ (fun ω => ∑ j ∈ s, f j ω) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact .const _
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact ((h (b.coord j)).smul (.const _)).add ih
  have hsum (ω : Ω) : ∑ j, f j ω = a ω := b.sum_repr _
  simpa only [hsum] using hh Finset.univ

theorem Approaches.coordinates {I : Type*} {l : Filter I} {f : I → Ω → E}
    (h : ∀ k : Dual ℝ E, Approaches μ l (fun i ω => k (f i ω)) (fun ω => k (a ω))) :
    Approaches μ l f a := by
  refine ⟨HasMoments.coordinates (fun k => (h k).target),MomentLimit.coordinates ?_⟩
  intro k
  simp only [map_zero,map_sub]
  exact (h k).error

theorem Rate.coordinates (e : f 0 =ᵐ[μ] a)
    (h : ∀ k : Dual ℝ E, Rate μ (fun t ω => k (f t ω)) (fun ω => k (a ω)) (fun ω => k (v ω))) :
    Rate μ f a v := by
  refine ⟨e,HasMoments.coordinates (fun k => (h k).base),Approaches.coordinates ?_⟩
  intro k
  simp only [map_smul,map_sub]
  exact (h k).quot

end QINilpotent.PaperI.Scaling
