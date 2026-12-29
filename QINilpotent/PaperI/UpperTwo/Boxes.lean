module

public import QINilpotent.PaperI.UpperTwo.Data

/-! Passing from the two families of physical powers to the simultaneous row bounds at each of the two letters. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {A : Diagonal T ι}
    {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Dual ℝ U → G → Hilbert μ} {m : Bool → U} {X : Bool → L}
    {M N : Submodule ℝ U} {τ : U →ₗ[ℝ] Dual ℝ U} {q : ℝ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    (H : Stratified e δ i c) (v : Basis Bool ℝ V)
    {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    (sys : Comparison S e (fun j => i (v j)) m T τ u)
    (h : Two A e u (fun j => i (v j)) m τ M N q)
    (list : Letters σ e (fun j => i (v j)) (lengths q))

include H list in
theorem of_rays {l : Dual ℝ U} {s : ℝ} (j : Bool)
    (ray : ∀ k, Ray e u (i (v k)) l (s / lengths q k)) :
    RowBound sys.R e σ (i (v j)) (lengths q j) l s where
  box := sys.row_box H v list l fun k =>
    ⟨_,(mul_div_cancel₀ _ (list.positive k).ne').le,ray k⟩
  ray := by rw [sys.rows]; exact ray j

include H sys h list in
theorem Two.projections (j : Bool) :
    Bound sys.R e σ (i (v j)) (lengths q j) (inward M) 1 ∧
    Bound sys.R e σ (i (v j)) (lengths q j) (outside M) q ∧
    Bound sys.R e σ (i (v j)) (lengths q j) (outside N) (2*q-1) := by
  refine ⟨fun l => of_rays H v sys list j (fun k => ?_),
    fun l => of_rays H v sys list j (h.outside_first l),
    fun l => of_rays H v sys list j (h.outside_second l)⟩
  exact (h.raw _ k).raise (le_div_self zero_le_one (h.pos k) (h.lengths_le k))

include H sys h list in
theorem Two.visible_rows (j : Bool) (k : ι ⊕ ι) :
    RowBound sys.R e σ (i (v j)) (lengths q j) (A.coordinates.r k) (passiveCost k) := by
  refine of_rays H v sys list j fun l => (h.visible k l).raise ?_
  exact le_div_self (by cases k <;> norm_num [passiveCost]) (h.pos l) (h.lengths_le l)

end QINilpotent.PaperI.Upper
