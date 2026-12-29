module

public import QINilpotent.PaperI.TransportInner.List
public import QINilpotent.PaperI.LoopInfimum.Powers

/-! Intrinsic bounds for the regular rows and the common-kernel quotient supply all the area costs on lists over the radical. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {G L Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {N : Submodule ℝ L} {m : L →ₗ[ℝ] U} {f : Dual ℝ U → G → Hilbert μ}
    {c k : ℕ} {C : CentralFiltration e c}
    {D J K : Subgroup G} {s b t : ℝ} {d : U} {Y : L} {l : Dual ℝ U}

open Loops

structure RadicalCosts (T : Triple U ℝ) (J : Subgroup G)
    (w : Dual ℝ U → G → ℝ≥0∞ → ℝ) (s b : ℝ) : Prop where
  nonneg : 0 ≤ s
  le : s ≤ b
  regular : prices T J w s
  measured : ModPower J w T.common b

omit [IsTopologicalGroup G] in
theorem radical_costs (rates : QINilpotent.PaperI.Ordered.Rates T D J (rowSize f)) :
    ∃ s b : ℝ, RadicalCosts T J (rowSize f) s b ∧ s+b < 1 := by
  obtain ⟨s,hs,hs',reg⟩ := rates.passive
  obtain ⟨b,bl,bh⟩ := exists_between (by linarith : 2/3 < 1-s)
  exact ⟨s,b,⟨hs,by linarith,reg,fun l hl => rates.measured l hl b bl⟩,by linarith⟩

namespace InnerLists
variable (h : InnerLists C S N m T f k) (reg : e.matches J (region N m T))
    (cost : RadicalCosts T J (rowSize f) s b)

include reg cost in
theorem bounds {α : Type} [Fintype α] (X : α → L) (hx : ∀ j, X j ∈ region N m T) :
    ListBounds T (h.model α).e h.vector (fun _ => 1) (h.row X) s b := by
  refine ⟨h.raw_rows X (fun j => (hx j).1),?_,?_⟩
  · intro l hl j
    exact ⟨s,(one_mul _).le,(h.power X j l s).mpr
      ((cost.regular l hl).ray reg (hx j) cost.nonneg)⟩
  intro l hl j
  exact ⟨b,(one_mul _).le,(h.power X j l b).mpr
    ((cost.measured l hl).ray reg (hx j) (cost.nonneg.trans cost.le))⟩

end InnerLists

end QINilpotent.PaperI.Transport
