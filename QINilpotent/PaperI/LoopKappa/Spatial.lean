module

public import QINilpotent.PaperI.LoopKappa.Mark
public import QINilpotent.PaperI.LoopEquations.Full
public import QINilpotent.PaperI.LoopEquations.Spatial

/-! The first equation on the spatial reader, with every non-principal term below the chosen height. -/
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

variable (j : SplitLinear μ T A y τ)
    (r : ∀ l, RayPower e (fun g p => size p (R.row l g)) X 1)

include z m hf I E t law hν j r

theorem error : Paid e ν σ μ u (R.error A) := by
  have hn := (by norm_num : (0:ℝ) ≤ 1/2).trans (le_max_left (1/2) a)
  have he : a < u := (le_max_right _ _).trans_lt z.raw
  obtain ⟨b,hb,hb'⟩ := exists_between z.margin
  have hs : ∀ k, half f k + a < b := fun k => by linarith [(bounds f k).2,z.first]
  have line := spatial_line E I m hf hn z.positive
    (fun l n p hp => (upper f l n p hp).trans (z.one.trans hb.le)) hs
    (by linarith [z.first] : a < b)
  have inc : Paid e ν σ μ u (density (Coordinates.frame f) R A) :=
    .of_varies (density_varies _ E) (line.strict ν law _ (by linarith : b-a < u) _).high
  have area := paid_full I E t law hν hf z.positive (le_max_right _ _)
    (fun l => by rw [div_self z.positive.ne']; exact r l)
    (show a ≤ a+u by linarith [z.positive]) (by linarith [z.raw] : max (1/2) a + a < a+u) τ
  rw [add_sub_cancel_left] at area
  exact spatial_error E j t law hν area inc hf hn z.raw

include hi

theorem equation :
    High (Square μ) (ν.map e.exp.symm)
      (Estimates.D law X (observe ν σ e (a+u) R.third) + observe ν σ e u (R.second (f.e i))) := by
  have err := error z m hf I E t law hν j r
  have quad : Paid e ν σ μ u (fun g ω => T.T (R.f g ω) (R.f g ω) A.i) := by
    rw [hi]
    exact paid_quadratic m _ (pair_right f i) z.pair
  have re : a+u-a = u := by ring
  have h₁ := marked_equation (d := a+u) I E law
    (by rw [re]; exact err) (by rw [re]; exact quad) (ν := ν)
  rwa [re,hi] at h₁

end Kappa

end QINilpotent.PaperI.Loops
