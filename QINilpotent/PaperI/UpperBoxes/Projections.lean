module

public import QINilpotent.PaperI.UpperBoxes.Rows

/-! The two projected maps and the residual readings have the simultaneous costs required in the area identity. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {ι κ Λ : Type} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {τ : U →ₗ[ℝ] Dual ℝ U} [Fintype ι] [DecidableEq ι] {A : Diagonal T ι}
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Dual ℝ U → G → Hilbert μ} {X : Axis ι κ Λ → L}
    {P : Plan A τ κ Λ} {δ q d s : ℝ} {S : Action G (Hilbert μ)}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {Δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [Fintype κ] [Fintype Λ]
    (H : Stratified e Δ i c) (v : Basis (Axis ι κ Λ) ℝ V)
    {σ : DyadicLaw G} (sys : Comparison S e (fun j => i (v j)) P.mark T τ u)
    (raw : RawRows e (fun j => i (v j)) u)
    (list : Letters σ e (fun j => i (v j)) (scale δ q))
    (W : Trial P (infima e (fun j => i (v j)) u) δ q d)
variable {l : Dual ℝ U}
include H sys raw list W
variable [FiniteDimensional ℝ U]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [Fintype κ] [Fintype Λ] H in
theorem Trial.plus_in (l : Dual ℝ U) (j : Axis ι κ Λ) :
    l.comp (plusMap P) ∈ raySpace sys.R e (i (v j)) (W.high / scale δ q j) :=
  projection_in A
    (fun k => below_in v sys raw list ((W.regular k).raise (W.uv.trans W.vh)) j)
    (fun k => below_in v sys raw list ((W.passive k).raise W.vh) j)
    P.big P.big_span (fun k => below_in v sys raw list (W.upper k) j) l

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [Fintype κ] [Fintype Λ] H in
theorem Trial.minus_in {s : ℝ} (le : W.low ≤ s) (l : Dual ℝ U) (j : Axis ι κ Λ) :
    l.comp (minusMap T τ) ∈ raySpace sys.R e (i (v j)) (s / scale δ q j) :=
  projection_in A
    (fun k => below_in v sys raw list ((W.regular k).raise (((W.uv.trans W.vh).trans W.hl).trans le)) j)
    (fun k => below_in v sys raw list ((W.passive k).raise ((W.vh.trans W.hl).trans le)) j)
    P.small P.small_span (fun k => below_in v sys raw list ((W.lower k).raise le) j) l

theorem Trial.maps (j : Axis ι κ Λ) :
    Bound sys.R e σ (i (v j)) (scale δ q j) (plusMap P) W.high ∧
    Bound sys.R e σ (i (v j)) (scale δ q j) (minusMap T τ) W.low ∧
    ∀ k, RowBound sys.R e σ (i (v j)) (scale δ q j)
      (Plan.rest (A := A) (τ := τ) k) W.hidden := by
  refine ⟨fun l => of_all_rays H v sys list j (W.plus_in v sys raw list l),
    fun l => of_all_rays H v sys list j (W.minus_in v sys raw list le_rfl l),fun k =>
    of_all_rays H v sys list j fun m => ?_⟩
  let D := raySpace sys.R e (i (v m)) (W.hidden / scale δ q m)
  have sm := W.minus_in v sys raw list W.lh (τ.flip (A.s k)) m
  have lg := below_in v sys raw list (W.last k) m
  rw [Plan.rest,LinearMap.comp_sub,LinearMap.comp_id]
  exact D.sub_mem lg sm

end QINilpotent.PaperI.Upper
