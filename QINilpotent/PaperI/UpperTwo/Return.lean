module

public import QINilpotent.PaperI.UpperTwo.Pure

/-! Return on the opposite letter. Neither letter needs to have non-zero marking. -/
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
    [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]

include H sys h list in
theorem Two.gains (j : Bool) :
    RayGain e (fun x p => size p (u (τ.flip (m j)) x)) (i (v (!j))) := by
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  let ν : Measure G := haar
  have hν := haar_log e δ ν H.smooth
  have := haar_right e δ ν H.smooth
  have := haar_inv e δ ν H.smooth
  let l := τ.flip (m j)
  have old : BoxCost 1 (sample σ (sys.R.row l)) :=
    sys.row_box H v list l fun k => ⟨1,by rw [mul_one]; exact h.lengths_le k,h.raw _ _⟩
  have test := h.read H v sys list hν j
  rw [sys.R.at_source] at test
  apply sys.toSystem.gain H v list hν old _ test (!j)
  · cases j <;> simp only [lengths,height,Bool.not_true,Bool.not_false] <;> linarith [h.up]
  · unfold height
    linarith [h.low,h.lengths_le j]

end QINilpotent.PaperI.Upper
