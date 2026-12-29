module

public import QINilpotent.PaperI.TransportEqual.Improve
public import QINilpotent.PaperI.OrderedDescent.Primitive
public import QINilpotent.PaperI.ListInside.Shifted

/-! A primitive on the distinguished flow gives a tested derivative on the whole list. Elimination at height zero then returns a primitive on the entire free group. -/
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
    {α : Type*} [Fintype α] [FiniteDimensional ℝ L]
    (H : Stratified e δ i c) (v : Basis α ℝ V)
    {σ : DyadicLaw G} {a : α → ℝ} {S : Action G (Hilbert μ)}
    {f : Dual ℝ U → G → Hilbert μ} {m : α → U} {s b : ℝ}
    (sys : Powers.System S e (fun j => i (v j)) m T f)
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    (list : Letters σ e (fun j => i (v j)) (fun _ => 1))
    (bounds : ListBounds T e (fun j => i (v j)) (fun _ => 1) f s b)
    (red : Reduced T) (le : s ≤ b) (lt : s+b < 1)
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
variable {d : U} (hd : Definite T d) (mr : ∀ j, m j ∈ radical T)
    {Y : α} (hy : m Y = d) {l : Dual ℝ U} (hl : l ∈ (radical T).dualAnnihilator)

include H sys list hν

omit [FiniteDimensional ℝ U] in
theorem derivative_of_primitive (Y : α) (l : Dual ℝ U) {p : Hilbert μ}
    (hp : PolyMoments μ p) (h : ∀ t : ℝ, f l (e.exp (t • i (v Y))) =
      S.T (e.exp (t • i (v Y))) p - p) :
    High (Square μ) (ν.map e.exp.symm)
      (Ordered.letter H v Y (sys.R.source e ν σ l)) := by
  obtain ⟨_,_,sh⟩ := list.shrinks H v
  have I := list.letter sys.R.strong sys.R.P Y
  have vel := (sys.equations Y).row_velocity l
  have along : Velocity e S (i (v Y)) (fun g => S.T g p) ((sys.equations Y).speed l) := by
    intro g
    have eq (t : ℝ) : S.T (g * e.exp (t • i (v Y))) p =
        (sys.R.row l (g * e.exp (t • i (v Y))) - sys.R.row l g) + S.T g p := by
      rw [S.mul,sys.R.row_add l g,add_sub_cancel_left,sys.rows,h,map_sub,sub_add_cancel]
    simp_rw [eq]
    exact ((vel g).sub_const _).add_const _
  have E : Ordered.letter H v Y (sys.R.source e ν σ l) = Ordered.letter H v Y
      (paired ν (shifted σ S p) (shifted_cont σ sys.R.strong p)) := by
    funext n
    apply LinearMap.ext
    intro φ
    exact (I.weak_derivative ν (stratifiedLaw H) (sys.R.regular l).continuous vel n φ).trans
      (I.weak_derivative ν (stratifiedLaw H) (sys.R.strong p) along n φ).symm
  rw [E]
  exact (sh.tested_single sys.R.strong sys.R.P (stratifiedLaw H) hν hp).high.derivative
    (squareCosts μ) H _

include bounds red le lt hd mr hy hl

theorem equal_primitive {p : Hilbert μ} (hp : PolyMoments μ p)
    (h : ∀ t : ℝ, f l (e.exp (t • i (v Y))) = S.T (e.exp (t • i (v Y))) p - p) :
    ∃ x : Hilbert μ, PolyMoments μ x ∧ ∀ g, f l g = S.T g x - x := by
  obtain ⟨P⟩ := representatives T
  obtain ⟨K,q⟩ := equal_equation H v sys list bounds red le (le_refl 0)
    (by simpa only [add_zero] using lt) hν P
  have der := derivative_of_primitive H v sys list hν Y l hp h
  have high := q.eliminate hd red mr hy hl (by
    change High _ _ (Ordered.letter H v Y (atHeight 0 (sys.R.source e ν σ l)))
    rwa [atHeight_id])
  change High _ _ (atHeight 0 (sys.R.source e ν σ l)) at high
  rw [atHeight_id] at high
  exact Ordered.primitive H v sys hν list bounds.raw l high

end QINilpotent.PaperI.Transport
