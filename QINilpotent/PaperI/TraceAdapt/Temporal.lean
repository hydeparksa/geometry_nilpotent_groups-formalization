module

public import QINilpotent.PaperI.TraceAdapt.Prices

/-! The time integrals are the fresh second increments since the first marking vanishes. Pair each with the price of its own incoming multiplier. -/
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

theorem time_arms (j : κ ⊕ ι) :
    ArmCost (partner z j/2) (K₀ (tr.equations none) (A.coordinates.e j)) := by
  have hz : (tr.B none).i = 0 := (tr.marks _).trans (E.zero _ A.derived)
  rw [show K₀ (tr.equations none) (A.coordinates.e j) =
    fun t : ℝ => (tr.R.second (A.coordinates.e j)).field (F.e.exp (t • F.i (v none))) from
    funext (zero_mark _ _ hz)]
  apply ray_arm (tr.R.second _).regular
  rcases j with j|i
  · exact A.kclose F v tr b FR zero z hν j
  have he : 3/2 + E.time A.Z < z.q :=
    by linarith [A.depth_zero FR zero,E.time_le B A.Z,z.other]
  exact E.run_kappa_uniform F v A.list tr (j := none) A.derived he i

include z in
theorem temporal_density : Paid F.e ν σ μ 0 (density A.coordinates tr.R (tr.B none)) := by
  obtain ⟨_,_,t⟩ := b.shrinks F.H v
  let h := tr.equations none
  have I : Letter F.e σ _ (F.i (v none)) 2 := b.letter tr.R.strong tr.R.P none
  have m := A.close_costs F v tr b FR zero z
  have inc := incoming_bound (A.adapted_cost F v tr z m) (A.adapted_pair F v tr b z m)
    (total z) h I (by norm_num) (A.time_arms F v tr b FR zero z hν)
  have he := inc.tested t (stratifiedLaw F.H) hν I (density_varies _ h).continuous
    (density_box h (A.raw F v tr b) zero_le_one _) (zero_lt_one.trans z.cheap) z.strict
  refine Paid.of_varies (density_varies _ h) ?_
  rw [observe,atHeight_id]
  exact he.high

end Plan

end QINilpotent.PaperI.Traces
