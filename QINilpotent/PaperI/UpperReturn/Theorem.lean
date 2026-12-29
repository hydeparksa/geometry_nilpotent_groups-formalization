module

public import QINilpotent.PaperI.UpperReturn.Physical

/-! At the bottom height the regular reading or a supported mixed reading would give a primitive. Away from the bottom we return all the tested rows. -/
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
variable [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    {l : Dual ℝ U}
include H sys raw list W

include hν in
theorem Trial.returned [Nonempty ι] (ex : Excluded A S u)
    (test : Readings P sys.R e ν σ δ q d) :
    Returned P (infima e (fun j => i (v j)) u) δ q d := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have two := W.positive H v sys raw list hν ex j (sub_nonneg.mpr W.height) (test.x j)
  have three (i) (hi : A.p i P.y ≠ 0) : 0 < d-3 :=
    W.positive H v sys raw list hν ex i (sub_nonneg.mpr (W.above (Plan.supported hi)))
      (test.mixed i hi)
  refine ⟨?_,fun i => W.physical H v sys raw list hν two (test.x i),
    fun i => W.physical H v sys raw list hν two (test.p i),fun i =>
      W.physical H v sys raw list hν ?_ (test.upper i),
    fun i => W.physical H v sys raw list hν ?_ (test.lower i),
    fun i hi => W.physical H v sys raw list hν (three i hi) (test.mixed i hi) .clock⟩
  · unfold bottom
    split
    · rename_i h
      obtain ⟨i,hi⟩ := P.hit h
      linarith [three i hi]
    linarith
  · have le : topLen δ q ≤ 2 := (W.len (.upper i)).2
    linarith
  have le : botLen δ q ≤ 2 := (W.len (.lower i)).2
  linarith

end QINilpotent.PaperI.Upper
