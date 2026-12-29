module

public import QINilpotent.PaperI.UpperTwo.Boxes

/-! The alternating form gives the only surviving first derivative at the two-length height. -/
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
    [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    [FiniteDimensional ℝ U]
include H sys h list hν

noncomputable def height (q : ℝ) := (1+3*q)/2

theorem Two.first (j : Bool) : High (Square μ) (ν.map e.exp.symm)
    (letter H v j (observe ν σ e (height q) sys.R.third) -
      atHeight (height q-lengths q j) (sys.R.source e ν σ (τ.flip (m j)))) := by
  obtain ⟨_,_,sh⟩ := list.shrinks H v
  obtain ⟨inside,first,second⟩ := h.projections H v sys list j
  have E := sys.equations j
  have I := list.letter sys.R.strong sys.R.P j
  have high : 11/6 < height q := by unfold height; linarith [h.low]
  have ok : lengths q j ≤ height q := by linarith [h.lengths_le j]
  have ar := area_split I E sh (stratifiedLaw H) hν (h.pos j) ok sys.skew h.le
    h.orthogonal inside first second (by unfold height; linarith [h.up])
    (by unfold height; linarith [h.up])
  have hi : (sys.B j).i ∈ T.first := (sys.marks j).symm ▸ h.passive j
  rw [← sys.marks j]
  exact passive_first I E sh (stratifiedLaw H) hν (h.pos j) A (sys.terms j)
    (h.visible_rows H v sys list j) (h.lengths_le j) high hi (sys.k_zero hi) ar

end QINilpotent.PaperI.Upper
