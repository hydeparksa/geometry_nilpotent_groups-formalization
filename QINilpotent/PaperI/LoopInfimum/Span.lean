module

public import QINilpotent.PaperI.LoopInfimum.Regular

/-! A family of passive bracket rows spans the regular readings. It suffices to take the half-weight basis elements. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    (f : Flag.Frame T ι) {x y : U} {l : Dual ℝ U}
variable {G : Type*} [Group G] [TopologicalSpace G] {D J : Subgroup G}
    {w : Dual ℝ U → G → ℝ≥0∞ → ℝ} {a : ℝ}

theorem passive_flip (hy : y ∈ T.first) (x : U) : (T.T.flip x).flip y = (T.T x).flip y := by
  apply LinearMap.ext
  intro z
  change T.T z x y = T.T x z y
  have hh := T.cyclic z x y
  rw [T.mem_first.mp hy,T.skew x y z] at hh
  linarith

theorem passive_regular (hy : y ∈ T.first) (x : U) :
    (T.T x).flip y ∈ (Traces.radical T).dualAnnihilator := by
  rw [← passive_flip hy]
  exact (Submodule.mem_dualAnnihilator _).mpr fun _ hz => hz _ _ hy

def generators : Set (Dual ℝ U) :=
  {l | ∃ i : ι, f.w i = 1/2 ∧ ∃ y ∈ T.first, l = (T.T (f.e i)).flip y}

theorem generator_mem (hl : l ∈ generators f) : l ∈ (Traces.radical T).dualAnnihilator := by
  obtain ⟨_,_,_,hy,rfl⟩ := hl
  exact passive_regular hy _

theorem generator_span [FiniteDimensional ℝ U] :
    (Traces.radical T).dualAnnihilator ≤ Submodule.span ℝ (generators f) := by
  let B := Submodule.span ℝ (generators f)
  suffices hh : B.dualCoannihilator ≤ Traces.radical T by
    change _ ≤ B
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := B)]
    exact fun _ hl => (Submodule.mem_dualAnnihilator _).mpr fun _ hx =>
      (Submodule.mem_dualAnnihilator _).mp hl _ (hh hx)
  intro x hx z y hy
  have he : (T.T x).flip y = 0 := by
    refine f.e.ext fun i => ?_
    change T.T x (f.e i) y = 0
    rw [show T.T x (f.e i) y = (T.T (f.e i)).flip y x from
      DFunLike.congr_fun (passive_flip hy (f.e i)) x]
    rcases (f.bounds i).1.eq_or_lt with hi | hi
    · exact (Submodule.mem_dualCoannihilator _).mp hx _ (Submodule.subset_span
        (show (T.T (f.e i)).flip y ∈ generators f from ⟨i,hi.symm,y,hy,rfl⟩))
    exact above_half f i hi x y hy
  exact DFunLike.congr_fun he z

theorem generators_bound [FiniteDimensional ℝ U] (rows : RowSize D w)
    (h : Height (prices T D w)) (ha : 0 ≤ a)
    (cost : ∀ l ∈ generators f, threshold (PowerOn D (w l)) ≤ a) : regularCost T D w ≤ a := by
  obtain ⟨s,hs,hp⟩ := h.witness
  refine Height.bound ha fun _ hb l hl => rows.span (ha.trans hb.le) ?_ (generator_span f hl)
  intro j hj
  exact (group_height hs (hp j (generator_mem f hj))).above ((cost _ hj).trans_lt hb)

end QINilpotent.PaperI.Loops
