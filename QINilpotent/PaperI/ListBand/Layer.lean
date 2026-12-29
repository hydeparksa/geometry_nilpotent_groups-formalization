module

public import QINilpotent.PaperI.ListBand.Control

/-! At every threshold all kernels below a first crossing see only the
restricted input. This is the localisation step in the transfer argument. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y z : Hilbert μ} {u v : ℤ → Hilbert μ} {s : Finset ℤ}
variable {ρ C M R : ℝ} {d : ℤ}
    {T U A : ℤ → Hilbert μ →L[ℝ] Hilbert μ}
variable {G : Type*} [Group G] {K : Set G}
    {S : ℤ → Action G (Hilbert μ)} {P : ∀ i, Spatial (S i)}

def Restricted (q : Shape) (s : Finset ℤ) (T : ℤ → Hilbert μ →L[ℝ] Hilbert μ)
    (u : ℤ → Hilbert μ) (x : Hilbert μ) (D : ℝ) : Prop :=
  ∀ {B : Set Ω} (hB : NullMeasurableSet B μ),
    (∫ ω, q.maximal s (fun i => T i (onEvent hB (u i))) ω ^ 2 ∂μ) ≤
      D ^ 2 * ∫ ω in B, x ω ^ 2 ∂μ

namespace Band

variable [IsProbabilityMeasure μ] {D : ℝ} {q : Shape}
    (b : Band P K T A R ρ) (av : Averages A M C d)

include b av

theorem level (mu : ∀ i ∈ s, HasMoments μ (u i : Ω → ℝ)) (hu : ∀ j ∈ s, |u j| ≤ x)
    (l2 : Restricted q s T u x D) :
    Local μ (2 * D) (q.maximal s (fun i => T i (u i))) x
      (fun ω => (R * total ρ) * peakField s (fun i => A i x) ω) := by
  apply q.local_of_cut
  intro t _
  let f i := T i (u i)
  let Y ω := (R * total ρ) * peakField s (fun i => A i x) ω
  let B := {ω | t < q.maximal s f ω + Y ω}
  have hB : NullMeasurableSet B μ := (measurableSet_lt measurable_const
    ((q.maximal_measurable s f).add (measurable_const.mul
      (peakField_measurable s (fun i => A i x))))).nullMeasurableSet
  refine ⟨_,fun i hi => b.moments i _ (onEvent_moments hB (mu i hi)),?_,l2 hB⟩
  intro i _
  let L := {ω | t < q.field (Shape.tail s i) f ω}
  have hL : NullMeasurableSet L μ := (measurableSet_lt measurable_const
    (q.measurable (Shape.tail s i) f)).nullMeasurableSet
  apply b.restrict hL hB _ (u i)
  intro g hg
  filter_upwards [b.tail_change av q hu (i := i) hg] with ω hw
  exact fun h => lt_of_lt_of_le h hw

end Band

noncomputable def transferCost (M C R ρ D : ℝ) (p : ℝ≥0∞) :=
  p.toReal * ((R * total ρ) * maxCost M C p) + (1+p.toReal) * (2 * D) * Real.exp 1

theorem Band.estimate [IsProbabilityMeasure μ] {D : ℝ} {q : Shape}
    (b : Band P K T A R ρ) (av : Averages A M C d)
    (mass : ∀ i c, A i (Lp.const 2 μ c) = Lp.const 2 μ (M*c))
    (ms : ∀ i ∈ s, HasMoments μ (A i x : Ω → ℝ))
    (mu : ∀ i ∈ s, HasMoments μ (u i : Ω → ℝ)) (mx : HasMoments μ (x : Ω → ℝ))
    (hu : ∀ j ∈ s, |u j| ≤ x) (hD : 0 ≤ D) (l2 : Restricted q s T u x D)
    {p : ℝ≥0∞} (hp : 2 ≤ p) (ht : p ≠ ∞) :
    lpNorm (q.maximal s (fun i => T i (u i))) p μ ≤
      transferCost M C R ρ D p * lpNorm x p μ := by
  have m (i : ℤ) (hi : i ∈ s) := b.moments i _ (mu i hi)
  have nn := mul_nonneg b.size (total_nonneg b.small)
  refine (b.level av mu hu l2).relative (q.maximal_moments m) mx
    ((peak_moments ms).scale _) (fun _ => q.trunc_nonneg _ _)
    (fun ω => mul_nonneg nn (peakField_nonneg s (fun i => A i x) ω))
    (mul_nonneg (by norm_num) hD) hp ht ?_
  have e := lp_scalar (μ := μ) p (R * total ρ) (peakField s (fun i => A i x))
  rw [abs_of_nonneg nn] at e
  rw [mul_assoc]
  exact e.le.trans (mul_le_mul_of_nonneg_left (av.maximum mass s mx ms hp ht) nn)

end QINilpotent.PaperI.Transfer
