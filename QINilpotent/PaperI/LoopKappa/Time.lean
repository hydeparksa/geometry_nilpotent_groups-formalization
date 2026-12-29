module

public import QINilpotent.PaperI.LoopKappa.Mark
public import QINilpotent.PaperI.LoopEquations.Full
public import QINilpotent.PaperI.LoopEquations.Time

/-! The pure second derivative on the time arm. Every unmarked fresh increment here is a physical second row. -/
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

namespace Kappa
variable {σ : DyadicLaw G} {w h a u : ℝ} {f : Flag.Frame T ι} {i : ι}
    (z : Range f i h w a u)
    (m : Measured σ R (Coordinates.frame f) (half f))
    (hf : Boxes μ σ (max (1/2) a) R.f)
    (I : Letter e σ S X a) (E : Equations R e X A) (hi : A.i = f.e i)
    (J : Letter e σ S Y 1) (F : Equations R e Y B) (hj : B.i = 0)
    {y : Dual ℝ U} {τ : U →ₗ[ℝ] Dual ℝ U}
variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {C q : ℝ} (t : Shrinks σ e C q) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))

variable (j : SplitLinear μ T B y τ)
    (r : ∀ l, RayPower e (fun g p => size p (R.row l g)) Y (1/2))
    (k : ∀ l v, h - half f l < v →
      RayPower e (fun g p => size p ((R.second (f.e l)).field g)) Y v)
include z m hf J F hj k

omit [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ L]
    [MeasurableSpace L] [BorelSpace L] in
theorem integrated {b : ℝ} (hb : h < b) :
    LineCost e Y (b-1) (sample σ (Loops.E (Coordinates.frame f) F)) := by
  have hn := (by norm_num : (0:ℝ) ≤ 1/2).trans (le_max_left (1/2) a)
  have he (l) : ArmCost (b-half f l) (K₀ F ((Coordinates.frame f).e l)) := by
    rw [show K₀ F ((Coordinates.frame f).e l) =
      fun t : ℝ => (R.second (f.e l)).field (e.exp (t • Y)) from funext (zero_mark F _ hj)]
    exact ray_arm (R.second (f.e l)).regular (k l _ (by linarith : h-half f l < b-half f l))
  have inc := incoming_cost F J m
    (fun l n p hp => (upper f l n p hp).trans (z.one.trans hb.le)) he
    (fun _ => by linarith)
  exact inc.line J (density_varies _ F).continuous (density_box F hf hn _) zero_lt_one
    (z.one.trans_lt hb)

variable (zero : ∀ g, size 2 ((R.second 0).field g) = 0)
    (ray : RayPower e (fun g p => size p (R.row y g)) Y w)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {incl : V →ₗ[ℝ] L} {δ : Dilations G} {n : ℕ} (H : Stratified e δ incl n)

include t law hν j r H zero ray in
theorem time :
    High (Square μ) (ν.map e.exp.symm)
      (Estimates.D law Y (Estimates.D law Y (observe ν σ e (a+u) R.third))) := by
  obtain ⟨b,hb,hb'⟩ := exists_between z.margin
  have line := integrated z m hf J F hj k hb
  have inc : Paid e ν σ μ (a+u-1) (density (Coordinates.frame f) R B) :=
    .of_varies (density_varies _ F) (line.strict ν law _ (sub_lt_sub_right hb' 1) _).high
  have ha := z.one.trans z.margin.le
  have area := paid_full J F t law hν hf zero_lt_one (le_max_left _ _)
    (fun l => by rw [div_one]; exact r l) ha (z.time.trans_lt z.margin) τ
  exact time_square J F j t law hν area inc hj zero ha H ray (by linarith [z.low,z.margin])

end Kappa

end QINilpotent.PaperI.Loops
