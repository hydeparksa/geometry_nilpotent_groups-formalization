module

public import QINilpotent.PaperI.TraceCloser.Costs

/-! At every admissible cost for the marked quadratic we can read the spatial second increment from the high estimate on the potential. -/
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
variable (z : Schedule (regularCost T E.D (costs E.u)))
variable [Fintype ι] [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    [MeasurableSpace F.L] [BorelSpace F.L] [MeasurableSpace F.G] [BorelSpace F.G]
    {ν : Measure F.G} [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    (hν : IsAddHaarMeasure (ν.map F.e.exp.symm))

include b FR zero hν

set_option maxHeartbeats 600000 in
theorem second_high (j : κ) :
    High (Square μ) (ν.map F.e.exp.symm)
      (observe ν σ F.e z.c (tr.R.second (A.m j))) := by
  obtain ⟨_,_,t⟩ := b.shrinks F.H v
  obtain ⟨_,terms⟩ := tr.terms
  have I : Letter F.e σ _ (F.i (v (some j))) 1 :=
    b.letter tr.R.strong tr.R.P (some j)
  let h := tr.equations (some j)
  have he := error_high (A.measured F v tr b) t (stratifiedLaw F.H) hν (A.raw F v tr b)
    I h (terms _) zero_lt_one le_rfl (by linarith [z.cost] : 2 < 2+(z.c-1))
  have hi : (tr.B (some j)).i ∈ B := (tr.marks _).symm ▸ A.marked j
  obtain ⟨r,hr,hp⟩ := (A.close_costs F v tr b FR zero z).marked hi
  have hh := marked_equation I h (stratifiedLaw F.H) he (ordered_quadratic hp (by linarith))
  rw [tr.marks,show 2+(z.c-1)-1 = z.c by ring] at hh
  have hm : Margin (E.depth B A.Z) (z.c-1) := by
    rw [A.depth_zero FR zero]
    exact .of_zero (sub_pos.mpr z.cost)
  have hg := A.positive_gain F v tr b FR zero hν hm
  have hd := hg.potential.derivative (squareCosts μ) F.H (F.i (v (some j)))
  have hr' := hh.sub (squareCosts μ) hd
  rw [add_sub_cancel_left] at hr'
  exact hr'

end Plan

end QINilpotent.PaperI.Traces
