module

public import QINilpotent.PaperI.UpperMixed.Clock
public import QINilpotent.PaperI.UpperMixed.Form

/-! The mixed case in §14 closes by the character criterion, including the bottom height three. -/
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

theorem Trial.none_spatial (j : Axis ι κ Λ) (hs : ∀ l, j ≠ .space (some l)) (ne : j ≠ .clock) :
    Good₀ ((∂₀ j ^ 2) M₀) := by
  rw [pow_two,mul_apply_eq_comp]
  cases j with
  | space l =>
    cases l with
    | none => exact W.passive_short H v sys raw list hν none
    | some l => exact (hs l rfl).elim
  | clock => contradiction
  | upper j =>
    exact W.repeated H v sys raw list hν (.upper j) ne (P.upper_mem j).1 (W.upper_self j)
  | lower j =>
    exact W.repeated H v sys raw list hν (.lower j) ne (P.lower_mem j) (W.lower_self j)

theorem Trial.mixed (a : P.mixed = true) : Good₀ M₀ := by
  let := hν
  apply clock_criterion H v P.factor
  · have c := W.clock H v sys raw list hν le_rfl (W.ordinary a)
    have g := High.sum (squareCosts μ) Finset.univ fun j _ =>
      (W.xx H v sys raw list hν j).smul (squareCosts μ) (P.factor j)
    simp only [smul_sub,Finset.sum_sub_distrib] at g
    simp only [P.clock_expansion,_root_.map_sum,map_smul,atHeight_sum,atHeight_smul] at c
    have e := c.sub (squareCosts μ) g
    rw [sub_sub_sub_cancel_right] at e
    exact e
  intro j ne
  by_cases hs : ∃ l, j = .space (some l)
  · obtain ⟨l,rfl⟩ := hs
    refine ⟨3,?_⟩
    rw [show (3:ℕ) = 2+1 by rfl,pow_succ',pow_two,mul_apply_eq_comp,mul_apply_eq_comp]
    exact W.short_cube H v sys raw list hν (W.above a) l
  exact ⟨2,W.none_spatial H v sys raw list hν j (not_exists.mp hs) ne⟩

end QINilpotent.PaperI.Upper
