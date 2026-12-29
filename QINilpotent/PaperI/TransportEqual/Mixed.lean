module

public import QINilpotent.PaperI.TransportEqual.Boxes
public import QINilpotent.PaperI.LoopSecond.Auto
public import QINilpotent.PaperI.LoopDisplacement.Projection

/-! One radical letter has length one and an arbitrary second letter has length two thirds. Two pure squares isolate the row read by the second letter. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [FiniteDimensional ℝ L]
    (H : Stratified e δ i c) (v : Basis Bool ℝ V)
    {σ : DyadicLaw G} {a : Bool → ℝ} {S : Action G (Hilbert μ)}
    {f : Dual ℝ U → G → Hilbert μ} {m : Bool → U} {s b : ℝ}
    (sys : Powers.System S e (fun j => i (v j)) m T f)
variable (list : Letters σ e (fun j => i (v j)) (Loops.travel (2/3)))
    (raw : RawRows e (fun j => i (v j)) f)
    (rs : ∀ l ∈ (radical T).dualAnnihilator, RayPower e (rowSize f l) (i (v true)) s)
    (rt : ∀ l ∈ (radical T).dualAnnihilator, RayPower e (rowSize f l) (i (v false)) b)

include raw rs rt

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem mixed_bounds :
    ListBounds T e (fun j => i (v j)) (Loops.travel (2/3)) f (max s (2/3*b)) 1 := by
  refine ⟨raw,?_,?_⟩
  · rintro l hl (_|_)
    · exact ⟨b,le_max_right _ _,rt l hl⟩
    exact ⟨s,(one_mul _).le.trans (le_max_left _ _),rs l hl⟩
  intro l _ j
  refine ⟨1,?_,raw l j⟩
  cases j <;> norm_num [Loops.travel]

include H sys list

theorem measured_power [FiniteDimensional ℝ U] [IsProbabilityMeasure μ]
    (red : Reduced T) (first : m true ∈ radical T) (hs : s < 1/3) (ht : b < 1/2)
    (x : U) {r : ℝ} (hr : 2/3 < r) :
    RayPower e (rowSize f ((T.T x).flip (m false))) (i (v true)) r := by
  by_cases high : 1 ≤ r
  · exact (raw _ _).raise high
  have hh : max s (2/3*b) < 1/3 := max_lt hs (by linarith)
  have bd := mixed_bounds v raw rs rt
  let z := Module.finBasis ℝ U
  have mr := bd.boxes H v sys list z
  have box := bd.full H v sys list (by rintro (_|_) <;> norm_num [Loops.travel])
  let d := 2/3+r
  have pair := split_below z red (show max s (2/3*b) ≤ 1 by linarith)
    (show max s (2/3*b)+1 < d by unfold d; linarith) x
  have h := Loops.second_list_auto H v sys list mr box zero_le_one x pair
  have lt (j : Bool) : Loops.travel (2/3) j < d := by
    cases j <;> norm_num [Loops.travel,d] <;> linarith
  have he := h lt ?_ false true ?_
  · simpa only [Loops.travel,Bool.cond_false,Bool.cond_true,d,add_sub_cancel_left,div_one]
      using! he
  · rintro (_|_)
    · exact ⟨1,by norm_num [Loops.travel,d]; linarith,raw _ _⟩
    exact ⟨s,by norm_num [Loops.travel,d]; linarith,rs _ (red.inner x first)⟩
  norm_num [Loops.travel,d]
  exact lt_of_not_ge high

end QINilpotent.PaperI.Transport
