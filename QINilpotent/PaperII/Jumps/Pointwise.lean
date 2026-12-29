module

public import QINilpotent.PaperII.Jumps.Enumeration

/-! The series of signed window contributions at a good level
reduces to the finite sum of jumps and hence vanishes. -/
@[expose] public section
namespace QINilpotent.PaperII.Jumps
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Counts Crossing Swept

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] {μ : Measure G}
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
    {K : Set G} {r t u : ℝ} {w : G} {C : ℝ≥0}
    {S : Set G} {d ε : ℝ} {τ : G → ℝ}
variable {ι : Type*} {B : ι → Set G}
    {q : ∀ j, Sheet H F f v (B j)} {R : ι → ℝ} {ρ : G → ℝ}
variable [BorelSpace G] [LocallyCompactSpace G] [IsIsometricSMul G G] [IsHaarMeasure μ]

theorem Good.zero (g : Good q w t) (c : Coordinate H.horizontal v τ)
    (u : Continuous F) (b : Continuous f) (k : HasCompactSupport f)
    (l : LocallyIntegrable ρ μ) (p : Local μ F ρ)
    (ds : Pairwise (Function.onFun Disjoint B))
    (z : ∀ j, Constant μ F ρ (q j).source (q j).target (R j)) :
    ∑' j, (q j).contribution (R j) (w,t) = 0 := by
  classical
  obtain ⟨E,h⟩ := g.events z
  have inj := distinct (E := E) ds (fun j => (h j).1)
  let J := active H.horizontal v F f B w t
  have : Finite J := g.active_finite c u b k inj
  let : Fintype J := Fintype.ofFinite J
  have all (x) (r) (a : F x = path H.horizontal w v r) (y : f x = t) :
      ∃ j ∈ (Finset.univ : Finset J), (E j).s = r ∧ x = (E j).x := by
    obtain ⟨j,rj,xj⟩ := g.exhaustive (E := E) (fun j => (h j).1) x r a y
    exact ⟨j,Finset.mem_univ _,rj,xj⟩
  have e := cancellation c u b k g.1 l p inj all
  let m := fun j => (q j).orientation * R j
  have r : (fun j => (q j).contribution (R j) (w,t)) = J.indicator m := by
    funext j
    by_cases v : j ∈ J
    · exact (indicator_of_mem v (fun _ => m j)).trans (indicator_of_mem v m).symm
    exact (indicator_of_notMem v (fun _ => m j)).trans (indicator_of_notMem v m).symm
  rw [r,← tsum_subtype,tsum_fintype]
  exact (Finset.sum_congr rfl fun j _ => (h j).2.symm).trans e

end QINilpotent.PaperII.Jumps
