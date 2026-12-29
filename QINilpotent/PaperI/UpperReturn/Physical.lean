module

public import QINilpotent.PaperI.UpperReturn.Setting

/-! Every tested row returns on every longer letter. At height zero the common primitive would violate the exclusion. -/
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

omit [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace L] [BorelSpace L] in
theorem Trial.old (l : Dual ℝ U) : BoxCost 2 (sample σ (sys.R.row l)) :=
  sys.row_box H v list l fun j => ⟨1,by simpa using (W.len j).2,raw l j⟩

include hν

theorem Trial.physical (hs : 0 < s) (test : Tested sys.R e ν σ l s) :
    Within (infima e (fun j => i (v j)) u) δ q l s := by
  intro j
  have ha := list.positive j
  apply (le_div_iff₀' ha).mp
  rcases lt_or_ge s (scale δ q j) with lt|le
  · have power := sys.toSystem.power H v list hν (W.old H v sys raw list l) hs
      (high_bounded test) j lt
    exact Loops.Height.le (div_pos hs ha).le power.1
  exact (Loops.Height.le zero_le_one (raw l j)).trans ((one_le_div ha).mpr le)

theorem Trial.positive (ex : Excluded A S u) (j : ι) (hs : 0 ≤ s)
    (test : Tested sys.R e ν σ (A.x j) s) : 0 < s := by
  rcases hs.eq_or_lt with he|lt
  · subst s
    unfold Tested at test
    rw [atHeight_id] at test
    exfalso
    apply ex j
    rw [← sys.rows (A.x j)]
    exact Returns.primitive hν H v list (sys.R.regular _).continuous
      (sys.R.row_add _) (W.old H v sys raw list _) (fun k => (sys.equations k).row_velocity _)
      (fun k => sys.centred k _) sys.R.strong sys.R.P test
  exact lt

end QINilpotent.PaperI.Upper
