module

public import QINilpotent.PaperI.TracePositive.Ordered
public import QINilpotent.PaperI.TracePositive.Time

/-! Paper I §11, eq:traceplus. Both the ordered spatial equations and the derived time equation have high square estimates at every admissible positive height. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {Ω G L U ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {f : Flag.Frame T ι}

variable {B : Submodule ℝ U} {E : Source e S f} {κ : Type} [Fintype κ]
    {r t s : ℝ} {X : Submodule ℝ (Dual ℝ U)} {l : Dual ℝ U}

namespace Plan
variable (A : Plan E B κ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : Geometry.Free.Model V E.n) (v : Basis (Option κ) ℝ V)
    (tr : E.Run F v A.list) {σ : DyadicLaw F.G}
    (b : Letters σ F.e (fun j => F.i (v j)) weights)

variable [Fintype ι] [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    [MeasurableSpace F.L] [BorelSpace F.L] [MeasurableSpace F.G] [BorelSpace F.G]
    {ν : Measure F.G} [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    (hν : IsAddHaarMeasure (ν.map F.e.exp.symm))

variable (zero : ∀ g, E.k 0 g 2 = 0) (h : Margin (E.depth B A.Z) s)

include b hν h zero

set_option maxHeartbeats 1000000 in
theorem positive_equation :
    Equation (stratifiedLaw F.H) ν σ (fun j => F.i (v j)) tr.R A.m (E.mark A.Z) s := by
  obtain ⟨_,_,t⟩ := b.shrinks F.H v
  obtain ⟨τ,terms⟩ := tr.terms
  have hs := A.positive h
  have raw := A.raw F v tr b
  have m := A.measured F v tr b
  have I (j : κ) : Letter F.e σ _ (F.i (v (some j))) 1 :=
    b.letter tr.R.strong tr.R.P (some j)
  constructor
  · intro j k
    have hh : (tr.B (some j)).i ∈ B := (tr.marks _).symm ▸ A.marked j
    have pair := A.ordered_positive F v tr b h hh k
    rw [show 1+s = 2+s-1 by ring] at pair
    have he := mixed_high m t (stratifiedLaw F.H) hν raw (I j) (tr.equations _) (terms _)
      zero_lt_one le_rfl (by linarith : 2 < 2+s) F.H (I k) (tr.equations _) zero_lt_one le_rfl pair
    rw [tr.marks,tr.marks,show 2+s-1-1 = s by ring] at he
    exact he
  have J : Letter F.e σ _ (F.i (v none)) 2 := b.letter tr.R.strong tr.R.P none
  let h₀ := tr.equations none
  obtain ⟨q,hq,ln⟩ := A.time_line F v tr b (A.time_gap h)
  have inc : Paid F.e ν σ μ (2+s-2) (density (Coordinates.frame f) tr.R (tr.B none)) :=
    .of_varies (density_varies _ h₀)
      (ln.strict ν (stratifiedLaw F.H) _ (sub_lt_sub_right hq 2) _).high
  have area := paid_full J h₀ t (stratifiedLaw F.H) hν raw (by norm_num) le_rfl
    (fun l => (E.run_ray F v A.list tr none).mpr (E.raw_derived A.derived _))
    (by linarith : 2 ≤ 2+s) (by linarith) τ
  have he := time_equation J h₀ (terms none) t (stratifiedLaw F.H) hν area inc
    ((tr.marks _).trans (E.zero _ A.derived)) (fun g => (tr.secondary _ g _).trans (zero _))
    (by linarith)
  rw [add_sub_cancel_left] at he
  exact he

end Plan

end QINilpotent.PaperI.Traces
