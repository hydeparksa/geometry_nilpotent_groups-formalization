module

public import QINilpotent.PaperI.TraceTime.Reading

/-! Paper I §11, eq:time1. The bound holds on both parts of the full list and also in the limiting case of a zero time letter. -/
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

namespace Source
variable (E : Source e S f) {B : Submodule ℝ U} {X Y : Submodule ℝ (Dual ℝ U)}
    {r t s : ℝ} {l : Dual ℝ U} {Z : L}
variable [Fintype ι] [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    (le : radical T ≤ B) (hZ : Z ∈ derived e E.N) {a : ℝ}
    (ha : (3+E.depth B Z)/4 ≤ a) (hr : a < r) (hr' : r < 1)


structure Full (B : Submodule ℝ U) (Z : L) (X : Submodule ℝ (Dual ℝ U)) (t : ℝ) : Prop where
  spatial : E.budget B X t
  time : ∀ l ∈ X, RayPower e (costs E.u l) Z (t/2)

omit [Fintype ι] [IsProbabilityMeasure μ] [FiniteDimensional ℝ U] in
theorem Full.raise {E : Source e S f} (h : E.Full B Z X t) (ht : t ≤ s) :
    E.Full B Z X s :=
  ⟨E.raised h.spatial ht, fun l hl => (h.time l hl).raise (by linarith)⟩

include le hZ
theorem time1 (hs : (3+E.depth B Z)/4 < s) : E.Full B Z T.common.dualAnnihilator s := by
  let a := (3+E.depth B Z)/4
  rcases le_total 1 s with h|h
  · exact ⟨E.raised (E.one _ _) h,fun _ _ => (E.raw_derived hZ _).raise (by linarith)⟩
  obtain ⟨r,hr,hr'⟩ := exists_between hs
  have hn : 0 ≤ r := by linarith [E.depth_nonneg B Z]
  have h₁ := E.time_reading le hZ (a := a) le_rfl hr (hr'.trans_le h)
  refine Full.raise (t := r) ⟨?_,?_⟩ hr'.le
  · intro l hl
    refine E.budget_span (K := readers f) hn ?_ _ (readers_span f hl)
    rintro _ ⟨i,y,rfl⟩
    exact E.ordinary_intrinsic hn (fun _ hx hm => (h₁ i y hx hm).1)
  intro l hl
  refine E.ray_span (K := readers f) (E.inside hZ) ?_ (readers_span f hl)
  rintro _ ⟨i,y,rfl⟩
  exact (h₁ i y E.N.zero_mem (by rw [map_zero]; exact B.zero_mem)).2

end Source

end QINilpotent.PaperI.Traces
