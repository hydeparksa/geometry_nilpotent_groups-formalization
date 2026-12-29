module

public import QINilpotent.PaperI.UpperCorrection.Theorem

/-! The time equation before the drift correction. The stationary scalar and full alternating area are negligible at the trial height. -/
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

theorem Trial.clock_density :
    Good₀ ((∂₀ .clock M₀ - atHeight (d-2) (read₀ (τ.flip P.y))) -
      observe ν σ e (d-2) (Loops.density_varies A.coordinates (sys.equations .clock))) := by
  obtain ⟨_,_,sh⟩ := list.shrinks H v
  let I := list.letter sys.R.strong sys.R.P .clock
  have E := sys.equations .clock
  have he : (sys.B .clock).i = P.y := sys.marks .clock
  have ar := W.area H v sys raw list hν .clock
  rw [scale] at ar
  have fixed := sys.R.shift_paid sh (stratifiedLaw H) hν E.fixed (sub_nonneg.mpr W.height)
  have b := W.marked_time H v sys raw list (ν := ν)
  have pay : Paid e ν σ μ (d-2) (fun g ω =>
      sys.R.main (sys.B .clock).i g ω + sys.R.error (sys.B .clock) g ω -
        τ (sys.R.f g ω) P.y - Loops.density A.coordinates sys.R (sys.B .clock) g ω) := by
    refine Loops.paid_congr ((fixed.add (ar.mul (1/2))).add (b.mul (1/2))) fun g => ?_
    filter_upwards [sys.k_zero P.time g,
      (sys.R.P.mp g).quasiMeasurePreserving.ae ((sys.terms .clock).expand A.coordinates)]
      with ω hw hω
    simp only [Potential.main,Potential.error,Loops.density,he,hw,Pi.zero_apply,hω,
      LinearMap.zero_apply]
    ring
  rw [letter,observe_derivative ν σ (stratifiedLaw H) I _ ((sys.R.main_varies _).add E.error)
    E.dM,scale,sys.R.at_source,← Loops.observe_sub,← Loops.observe_sub]
  exact pay.observe_high _

end QINilpotent.PaperI.Upper
