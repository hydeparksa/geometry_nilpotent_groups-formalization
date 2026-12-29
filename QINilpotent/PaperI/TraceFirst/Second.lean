module

public import QINilpotent.PaperI.TraceFirst.Counts

/-! Pure squares of a spatial second increment give the first set of readings by differentiation on the reader. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {B : Submodule ℝ U} {x y : U}
    {X Y : Submodule ℝ (Dual ℝ U)} {C : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U)}
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Z Z' : L} {S : Action G (Hilbert μ)}
    {R : Powers.Potential S T} {A A' : Coefficients Ω U}
    {σ : DyadicLaw G} {a b d u v s t : ℝ} {l k : Dual ℝ U}
namespace First

variable {ι : Type*} [Fintype ι] {f : Flag.Frame T ι}
    {r h m : ℝ} (z : Scales a r h m)

variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {n : ℕ} (H : Stratified e δ i n)
    (V₀ : Basis (Option Bool) ℝ V)
    {p : Option Bool → U} {y₀ : Option Bool → Dual ℝ U}
    {g : Dual ℝ U → G → Hilbert μ} {k₀ : U → G → ℝ≥0∞ → ℝ}
    (tr : Trial S e (fun j => i (V₀ j)) p y₀ T g k₀)
    (b₀ : Letters σ e (fun j => i (V₀ j)) (scale a))
    (q : Counts σ tr.R f B a m) (le : radical T ≤ B)
    (inside : ∀ j, p (some j) ∈ B)
    (fresh : ∀ j, OnArm e tr.R (i (V₀ (some j))) 1 (Traces.mixed T B) h)
    (raw : ∀ l, RayPower e (fun z p => size p (tr.R.row l z)) (i (V₀ none)) 1)
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))

include z H b₀ q le inside fresh raw hν

omit [IsInvInvariant ν] in
theorem second_read (j : Bool) :
    High (Square μ) (ν.map e.exp.symm)
      (observe ν σ e r (tr.R.first.map ((T.T (p (some j))).flip (p none)))) := by
  have pair := unmarked z q le (inside j)
  have hh : High (Square μ) (ν.map e.exp.symm)
      (observe ν σ e (a+r) (tr.R.second (p (some j)))) := by
    apply High.of_powers H (squareCosts μ) V₀
    intro k
    refine ⟨2,?_⟩
    rw [pow_two,mul_apply_eq_comp]
    have I := b₀.letter tr.R.strong tr.R.P k
    have ha := b₀.positive k
    have hκ : scale a k < 2*a := by cases k <;> simp only [scale] <;> linarith [z.low]
    refine pair_square I (tr.equations k) q.full zero_le_one ha pair hκ ν _
      (stratifiedLaw H) z.above (s := match k with | none => 1 | some _ => h/1) ?_ ?_
    · rw [tr.marks]
      cases k
      · exact raw _
      exact fresh _ _ (mixed_row T B (inside j) (inside _))
    cases k <;> simp only [scale] <;> linarith [z.above,z.cheap]
  have J := b₀.letter tr.R.strong tr.R.P none
  have high := hh.derivative (squareCosts μ) H (i (V₀ none))
  have ln := pair_line J (tr.equations none) q.full zero_le_one z.positive pair
    (by change a < 2*a; linarith [z.positive])
  have he := second_reading J (tr.equations none) _ ν _ (stratifiedLaw H) high ln
    (sub_lt_sub_right z.above _)
  rw [tr.marks,scale,add_sub_cancel_left] at he
  exact he

end First

end QINilpotent.PaperI.Traces
