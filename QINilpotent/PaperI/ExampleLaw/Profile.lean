module

public import QINilpotent.PaperI.ExampleLaw.Differential
public import QINilpotent.PaperI.ExampleLaw.Expansion

/-! A pointwise series of displacements. The displacements themselves may grow. Boundedness is only required for each summand separately and uniformly for partial sums of derivatives. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open Paths Scaling Cuts Mark MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal NNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]


structure PlaneField (f : Ω → Plane) : Prop where
  measurable : Measurable f
  bounded : ∃ C : ℝ, ∀ ω, ‖f ω‖ ≤ C

theorem PlaneField.row {f : Ω → Plane} (h : PlaneField f) (l : Dual ℝ Plane) :
    Signal (fun ω => l (f ω)) := by
  obtain ⟨C,hC⟩ := h.bounded
  exact ⟨l.toContinuousLinearMap.continuous.measurable.comp h.measurable,
    ‖l.toContinuousLinearMap‖ * C,fun ω => (l.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC ω) (norm_nonneg _))⟩

variable {T : System μ} {P : Family T}

structure Profile (P : Family T) where
  d : ℕ → Ω → Plane
  p : ℕ → V → Ω → Plane
  value : ∀ i, PlaneField (d i)
  slope : ∀ i v, PlaneField (p i v)
  diff : ∀ i v ω, HasDerivAt (fun t : ℝ => d i (T.shift (e.exp (t • v)) ω)) (p i v ω) 0
  limit : ∀ v ω, Tendsto (fun n => ∑ i ∈ Finset.range n, p i v ω) atTop
    (𝓝 ((P.B ω 1 v).1-v.1))
  bound : ∀ v, ∃ C : ℝ, ∀ (n : ℕ) ω, ‖∑ i ∈ Finset.range n, p i v ω‖ ≤ C

namespace Profile
variable (A : Profile P)

noncomputable def displacement (i : ℕ) (l : Dual ℝ Plane) : Hilbert μ :=
  scalar μ (fun ω => l (A.d i ω))

noncomputable def velocity (i : ℕ) (v : V) (l : Dual ℝ Plane) : Hilbert μ :=
  scalar μ (fun ω => l (A.p i v ω))

theorem hasD (i : ℕ) (v : V) (l : Dual ℝ Plane) :
    T.S.HasD e v (A.displacement i l) (A.velocity i v l) :=
  System.Along.hasD (fun ω =>
    l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (A.diff i v ω))
    ((A.value i).row l) ((A.slope i v).row l)

theorem ae_sum (n : ℕ) (v : V) (l : Dual ℝ Plane) :
    ⇑(∑ i ∈ Finset.range n, A.velocity i v l) =ᵐ[μ]
      fun ω => l (∑ i ∈ Finset.range n, A.p i v ω) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,map_zero]
    exact Lp.coeFn_zero _ _ _
  | succ n ih =>
    simp only [Finset.sum_range_succ,map_add]
    filter_upwards [Lp.coeFn_add (∑ i ∈ Finset.range n, A.velocity i v l) (A.velocity n v l),
      ih,((A.slope n v).row l).rep μ] with ω hw hh he
    rw [hw,Pi.add_apply,hh]
    exact congrArg (_ + ·) he

end Profile


end QINilpotent.PaperI.Examples.Heis
