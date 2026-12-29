module

public import QINilpotent.PaperI.TraceZero.Mixed
public import QINilpotent.PaperI.TraceZero.Error

/-! The undamped trace has exactly the same signs as the positive trace. Hence the mixed rows have square estimates at height zero. -/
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

universe w
variable (FR : Heat.Input.{0,w}) (zero : ∀ g, E.k 0 g 2 = 0)
variable [Fintype ι] [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    [MeasurableSpace F.L] [BorelSpace F.L] [MeasurableSpace F.G] [BorelSpace F.G]
    {ν : Measure F.G} [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    (hν : IsAddHaarMeasure (ν.map F.e.exp.symm))

include b FR zero hν


set_option maxHeartbeats 800000 in
theorem zero_equation :
    Equation (stratifiedLaw F.H) ν σ (fun j => F.i (v j)) tr.R A.m (E.mark A.Z) 0 := by
  obtain ⟨_,_,t⟩ := b.shrinks F.H v
  obtain ⟨τ,terms⟩ := tr.terms
  have I (j : κ) : Letter F.e σ _ (F.i (v (some j))) 1 :=
    b.letter tr.R.strong tr.R.P (some j)
  constructor
  · intro j k
    have hh : (tr.B (some j)).i ∈ B := (tr.marks _).symm ▸ A.marked j
    have hd := A.depth_zero FR zero
    have pair := A.ordered_small F v tr b (s := 0) (by linarith)
      (by linarith [E.strict.t_lt]) hh k
    rw [add_zero] at pair
    have he := mixed_zero t (stratifiedLaw F.H) hν (I j) (tr.equations _) (I k) (tr.equations _)
      F.H (A.error_zero F v tr b FR zero hν j) pair
    rw [tr.marks,tr.marks] at he
    rw [add_zero]
    exact he
  have J : Letter F.e σ _ (F.i (v none)) 2 := b.letter tr.R.strong tr.R.P none
  let z := Schedule.choose E.strict.t_lt
  have inc := A.temporal_density F v tr b FR zero z hν
  have area := A.actual_area F v tr b ν none τ
  rw [weights] at area
  have he := time_equation J (tr.equations none) (terms none) t (stratifiedLaw F.H) hν area
    (by rw [sub_self]; exact inc) ((tr.marks _).trans (E.zero _ A.derived))
    (fun g => (tr.secondary _ g _).trans (zero _)) le_rfl
  rw [sub_self] at he
  rw [add_zero]
  exact he

theorem zero_gain : Gains F.e ν σ tr.R B (E.mark A.Z) 0 :=
  heat_gain F v hν FR b tr.toSystem (A.raw F v tr b) A.marks_span A.trace
    (A.zero_equation F v tr b FR zero hν)

end Plan

end QINilpotent.PaperI.Traces
