module

public import QINilpotent.PaperI.LoopComparison.Schedule

/-! The derived equation and its second derivative, at any height with the prescribed strict margins. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {A B : Coefficients Ω U}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]

variable [IsTopologicalGroup G] {σ : DyadicLaw G} {w d b u : ℝ} {f : Flag.Frame T ι}
    (z : Schedule b d u w)
    (m : Measured σ R (Coordinates.frame f) (fee f d))
    (hf : Boxes μ σ 1 R.f)
    (J : Letter e σ S Y b) (F : Equations R e Y B) (hj : B.i = 0)
    (k : ∀ l v, 1 - (f.w l:ℝ)/2 + w/2 < v →
      RayPower e (fun g p => size p ((R.second (f.e l)).field g)) Y v)

include z m hf J F hj k

theorem time_line {q : ℝ} (ho : 1 + d < q) (hy : b+b*w < q) :
    LineCost e Y (q-b) (sample σ (E (Coordinates.frame f) F)) := by
  have he (l) : ArmCost ((q - fee f d l)/b) (K₀ F ((Coordinates.frame f).e l)) := by
    rw [show K₀ F ((Coordinates.frame f).e l) =
      fun t : ℝ => (R.second (f.e l)).field (e.exp (t • Y)) from funext (zero_mark F _ hj)]
    exact ray_arm (R.second (f.e l)).regular (k l _ (z.product f l ho hy))
  have inc := incoming_cost F J m
    (fun l n p hp => (fee_total f z.cost.1 l n p hp).trans (show 2*d ≤ q by linarith [z.last]))
    he (fun l => by rw [mul_div_cancel₀ _ z.positive.ne',add_sub_cancel])
  exact inc.line J (density_varies _ F).continuous (density_box F hf zero_le_one _)
    z.positive (by linarith [z.first,z.high])

variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {C ρ : ℝ} (t : Shrinks σ e C ρ) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))

variable {y : Dual ℝ U} {τ : U →ₗ[ℝ] Dual ℝ U} (terms : SplitLinear μ T B y τ)
    (r : ∀ l, RayPower e (fun g p => size p (R.row l g)) Y (1/2))
    (zero : ∀ g, size 2 ((R.second 0).field g) = 0)
    (ray : RayPower e (fun g p => size p (R.row y g)) Y w)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {n : ℕ} (H : Stratified e δ i n)
include t law hν terms r zero ray H

theorem time_tests :
    High (Square μ) (ν.map e.exp.symm)
      (Estimates.D law Y (observe ν σ e (b+u) R.third) - observe ν σ e u (R.first.map y)) ∧
    High (Square μ) (ν.map e.exp.symm)
      (Estimates.D law Y (Estimates.D law Y (observe ν σ e (b+u) R.third))) := by
  obtain ⟨q,ho,hy,hq⟩ := z.gap
  have ln := time_line z m hf J F hj k ho hy
  have inc : Paid e ν σ μ (b+u-b) (density (Coordinates.frame f) R B) :=
    .of_varies (density_varies _ F) (ln.strict ν law _ (sub_lt_sub_right hq b) _).high
  have ha : b ≤ b+u := by linarith [z.positive_u]
  have area := paid_full J F t law hν hf z.positive (show b/2 ≤ 1 by linarith [z.high])
    (fun l => by rw [div_right_comm,div_self z.positive.ne']; exact r l)
    ha (by linarith [z.old,z.first]) τ
  refine ⟨?_,time_square J F terms t law hν area inc hj zero ha H ray (by linarith [z.young])⟩
  simpa only [add_sub_cancel_left] using time_equation J F terms t law hν area inc hj zero ha

end QINilpotent.PaperI.Loops
