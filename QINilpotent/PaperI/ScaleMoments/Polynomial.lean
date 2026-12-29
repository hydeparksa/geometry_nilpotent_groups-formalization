module

public import QINilpotent.PaperI.ScaleMoments.Multiply

/-! Polynomial substitution for finite moments and their deterministic limits. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω E F I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : I → Ω → E} {h : I → Ω → F}
    {l : Filter I} {m : Filter J} {a b : E} {d : F} {p : ℝ≥0∞}
variable [IsProbabilityMeasure μ] [NormedSpace ℝ E] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E]

theorem HasMoments.poly {u : Ω → E} (s : HasMoments μ u) {A : E → F} (hA : PolynomialMap A) :
    HasMoments μ (fun ω => A (u ω)) := by
  induction hA with
  | const v => exact .const _
  | add _ _ h k => exact h.add k
  | factor v _ h => exact (s.linear v).smul h

theorem MomentLimit.poly (s : MomentLimit μ l f a) {A : E → F} (hA : PolynomialMap A) :
    MomentLimit μ l (fun i ω => A (f i ω)) (A a) := by
  induction hA with
  | const v => exact .const _
  | add _ _ h k => exact h.add k
  | factor v _ h => exact (s.linear v).smul h

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem MomentLimit.all (s : MomentLimit μ l f a) (ht : p ≠ ∞) :
    Tendsto (fun i => lpNorm (fun ω => f i ω - a) p μ) l (𝓝 0) := by
  rcases le_total 1 p with hp|hp
  · exact s.dist p hp ht
  apply squeeze_zero' (Eventually.of_forall fun _ => lpNorm_nonneg) _ (s.dist 1 le_rfl (by simp))
  filter_upwards [s.mem] with i hi
  exact mono hp ((hi.sub (.const a)) _ (by simp))

theorem MomentLimit.coordinates (v : ∀ a' : Dual ℝ E,
    MomentLimit μ l (fun i ω => a' (f i ω)) (a' a)) :
    MomentLimit μ l f a := by
  let b := finBasis ℝ E
  let A (j : Fin (finrank ℝ E)) (i : I) (ω : Ω) := b.coord j (f i ω) • b j
  have t (j : Fin (finrank ℝ E)) : MomentLimit μ l (A j) (b.coord j a • b j) :=
    (v (b.coord j)).smul (.const _)
  have he (z : E) : ∑ j, b.coord j z • b j = z := b.sum_repr z
  simpa only [A,he] using MomentLimit.sum Finset.univ (fun j _ => t j)

end QINilpotent.PaperI.Scaling
