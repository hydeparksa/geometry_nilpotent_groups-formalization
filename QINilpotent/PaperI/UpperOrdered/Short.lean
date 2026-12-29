module

public import QINilpotent.PaperI.UpperOrdered.Interior

/-! The two short orders distinguish the two visible coordinates. The reverse order and the passive square vanish. -/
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

theorem Trial.xx (j : ι) :
    Good₀ (∂₀ (.space (some j)) (∂₀ (.space (some j)) M₀) -
      atHeight (d-2) (read₀ (A.p j))) := by
  have E := W.hessian H v sys raw list hν (some j) (.space (some j))
    (by rw [scale]; linarith [W.height])
  rw [scale,show d-1-1 = d-2 by ring,Plan.mark,A.slot_e,map_neg,atHeight_neg,
    ← sub_eq_add_neg] at E
  exact E

theorem Trial.px (j : ι) :
    Good₀ (∂₀ (.space none) (∂₀ (.space (some j)) M₀) +
      atHeight (d-2) (read₀ (A.x j))) := by
  have E := W.hessian H v sys raw list hν (some j) (.space none)
    (by rw [scale]; linarith [W.height])
  have slot : Ordered.slot T (A.e j) A.d = A.x j := LinearMap.ext fun x => by
    rw [slot_apply,A.row,A.unit,A.xd,zero_mul,mul_one,sub_zero]
  rw [scale,show d-1-1 = d-2 by ring,Plan.mark,Plan.mark,slot] at E
  exact E

theorem Trial.passive_short (j : Option ι) :
    Good₀ (∂₀ (.space j) (∂₀ (.space none) M₀)) := by
  have E := W.hessian H v sys raw list hν none (.space j)
    (by rw [scale]; linarith [W.height])
  have zero : slot T A.d (P.mark (.space j)) = 0 :=
    LinearMap.ext fun x => T.mem_first.mp A.passive x _
  have E₀ : P.mark (.space none) = A.d := rfl
  rw [E₀,zero,map_zero,show atHeight (d-1-scale δ q (.space j : Axis ι κ Λ))
    (0 : Family e μ) = 0 from (heightMap e μ _).map_zero,add_zero] at E
  exact E

theorem Trial.yx (a : P.mixed = true) (j : ι) :
    Good₀ (∂₀ .clock (∂₀ (.space (some j)) M₀) +
      (A.p j P.y) • atHeight (d-3) (read₀ (A.x j))) := by
  have E := W.hessian H v sys raw list hν (some j) .clock
    (by rw [scale]; linarith [W.above a])
  have slot : Ordered.slot T (A.e j) P.y = A.p j P.y • A.x j := LinearMap.ext fun x => by
    rw [slot_apply,A.row,(A.first P.y).mp P.time j,zero_mul,sub_zero,
      LinearMap.smul_apply,smul_eq_mul,mul_comm]
  rw [scale,show d-1-2 = d-3 by ring,Plan.mark,Plan.mark,slot,map_smul,atHeight_smul] at E
  exact E

end QINilpotent.PaperI.Upper
