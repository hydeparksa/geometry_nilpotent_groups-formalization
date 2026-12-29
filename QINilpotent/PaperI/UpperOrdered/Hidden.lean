module

public import QINilpotent.PaperI.UpperOrdered.Short

/-! First and second derivatives along the auxiliary directions. The incoming constant disappears after the second derivative. -/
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
    [SFinite ν] [FiniteDimensional ℝ U]
include H sys raw list W hν
local notation "∂₀" => letter H v
local notation "M₀" => observe ν σ e d sys.R.third
local notation "read₀" => sys.R.source e ν σ
local notation "Good₀" => High (Square μ) (ν.map e.exp.symm)

theorem Trial.auxiliary (j : Axis ι κ Λ) (ne : j ≠ .clock) (mem : P.mark j ∈ T.common) :
    Good₀ (∂₀ j M₀ - atHeight (d-scale δ q j) (read₀ (τ.flip (P.mark j)))) := by
  let I := list.letter sys.R.strong sys.R.P j
  have E := sys.equations j
  have h : (sys.B j).i ∈ T.common := (sys.marks j).symm ▸ mem
  have zero : Paid e ν σ μ (d-scale δ q j) (sys.R.main (sys.B j).i) := by
    refine Loops.paid_congr (Paid.zero (e := e) (ν := ν) (σ := σ) (μ := μ) (d := d-scale δ q j)) ?_
    intro g
    filter_upwards [sys.k_zero (T.common_le_first h) g] with ω hw
    simp [Potential.main,hw,T.mem_common.mp h]
  rw [letter,first_observation ν σ (stratifiedLaw H) I E,add_sub_assoc]
  exact (zero.observe_high _).add (squareCosts μ) (W.remainder H v sys raw list hν j ne)

theorem Trial.repeated (j : Axis ι κ Λ) (ne : j ≠ .clock) (mem : P.mark j ∈ T.common)
    (lt : scale δ q j * (1 + infima e (fun j => i (v j)) u (τ.flip (P.mark j)) j) < d) :
    Good₀ (∂₀ j (∂₀ j M₀)) := by
  let l := τ.flip (P.mark j)
  let r := infima e (fun j => i (v j)) u l j
  obtain ⟨s,a,b⟩ := exists_between (show r < (d-scale δ q j) / scale δ q j from
    (lt_div_iff₀' (list.positive j)).mpr (by unfold r l; linarith))
  have p : Ray e u (i (v j)) l s := (Loops.ray_height zero_le_one (raw l j)).above a
  have y := Ordered.fresh H v sys.toSystem list ν j p ((lt_div_iff₀' (list.positive j)).mp b)
  have f := (W.auxiliary H v sys raw list hν j ne mem).derivative (squareCosts μ) H (i (v j))
  rw [map_sub] at f
  have g := f.add (squareCosts μ) y
  rw [sub_add_cancel] at g
  exact g

end QINilpotent.PaperI.Upper
