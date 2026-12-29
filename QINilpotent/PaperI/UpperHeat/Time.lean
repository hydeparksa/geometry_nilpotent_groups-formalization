module

public import QINilpotent.PaperI.UpperHeat.Density

/-! The clock has the asserted drift at the trial height, including the endpoint of height two. -/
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

theorem Trial.drift_time (a : P.mixed = false) (small : W.v < 1)
    (room : W.v + W.slope < d) {β : ι → Hilbert μ}
    (D : Slopes sys.R A e (i (v .clock)) W.slope β) :
    Good₀ ((∂₀ .clock M₀ - atHeight (d-2) (read₀ (τ.flip P.y))) -
      combine D.poly (W.x_moments H v sys raw list (ν := ν))) := by
  obtain ⟨_,_,sh⟩ := list.shrinks H v
  have I : Letter e σ S (i (v .clock)) 2 := list.letter sys.R.strong sys.R.P .clock
  have hy : (sys.B .clock).i ∈ T.common := by rw [sys.marks]; exact (P.heat a).1
  have hf := Boxes.of_rows sys.R.first (by norm_num : (0:ℝ) ≤ 2) (W.old H v sys raw list)
  have he := D.high (sys.equations .clock) hy (fun _ hx => sys.k_zero hx)
    I (W.measured H v sys raw list) sh (stratifiedLaw H) hν hf (W.pos.trans_le W.uv) small
    (by linarith [(W.space small).1]) W.height room
    (fun j => W.first_moments H v sys raw list (ν := ν) (A.x j))
  have g := (W.clock_density H v sys raw list hν).add (squareCosts μ) he
  rw [← add_sub_assoc,sub_add_cancel] at g
  exact g

end QINilpotent.PaperI.Upper
