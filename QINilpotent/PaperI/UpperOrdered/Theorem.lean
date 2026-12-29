module

public import QINilpotent.PaperI.UpperOrdered.Hidden

/-! Once the third potential is controlled, all selected observations are controlled with the exact normalisations used in the return. -/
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

theorem Trial.readings (main : Good₀ M₀) : Readings P sys.R e ν σ δ q d := by
  let c₀ := squareCosts μ
  have one (j : Axis ι κ Λ) : Good₀ (∂₀ j M₀) := main.derivative c₀ H (i (v j))
  have two (j k : Axis ι κ Λ) : Good₀ (∂₀ k (∂₀ j M₀)) :=
    (one j).derivative c₀ H (i (v k))
  have aux (j : Axis ι κ Λ) (ne : j ≠ .clock) (mem : P.mark j ∈ T.common) :
      Tested sys.R e ν σ (τ.flip (P.mark j)) (d-scale δ q j) := by
    have e := (one j).sub c₀ (W.auxiliary H v sys raw list hν j ne mem)
    rw [sub_sub_cancel] at e
    exact e
  refine ⟨fun j => ?_,fun j => ?_,fun j => aux (.upper j) (by simp) (P.upper_mem j).1,
    fun j => aux (.lower j) (by simp) (P.lower_mem j),fun j hj => ?_⟩
  · have e := (W.px H v sys raw list hν j).sub c₀ (two (.space (some j)) (.space none))
    rw [add_sub_cancel_left] at e
    exact e
  · have e := (two (.space (some j)) (.space (some j))).sub c₀ (W.xx H v sys raw list hν j)
    rw [sub_sub_cancel] at e
    exact e
  have e := (W.yx H v sys raw list hν (Plan.supported hj) j).sub c₀
    (two (.space (some j)) .clock)
  rw [add_sub_cancel_left] at e
  have a := e.smul c₀ (A.p j P.y)⁻¹
  rw [inv_smul_smul₀ hj] at a
  exact a

theorem Trial.short_cube (a : 3 ≤ d) (j : ι) :
    Good₀ (∂₀ (.space (some j)) (∂₀ (.space (some j)) (∂₀ (.space (some j)) M₀))) := by
  have e := (W.xx H v sys raw list hν j).derivative (squareCosts μ) H (i (v (.space (some j))))
  rw [map_sub] at e
  have f := shifted_row H v sys list hν (.space (some j)) (A.p j)
    (s := d-2) (by rw [scale]; linarith)
  have g := e.add (squareCosts μ) f
  rw [sub_add_cancel] at g
  exact g

end QINilpotent.PaperI.Upper
