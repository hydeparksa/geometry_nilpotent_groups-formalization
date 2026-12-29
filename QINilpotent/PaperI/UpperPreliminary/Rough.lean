module

public import QINilpotent.PaperI.UpperPreliminary.Raise

/-! Above the preliminary height all passive readings are negligible. Pure powers suffice there, even on the clock. -/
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

omit hν [ν.IsInvInvariant] [BorelSpace L] [ν.IsMulRightInvariant] [SFinite ν]
    [FiniteDimensional ℝ U] in
theorem Trial.passive_high (j : ι) (lt : W.v < s) : Good₀ (atHeight s (read₀ (A.p j))) := by
  have E := (of_price H v sys raw list (W.passive j) .clock).box
  exact ((E.weak ν (e := e) (sample_cont σ (sys.R.regular _).continuous)).strict _ lt).high

theorem Trial.rough (lt : 2+W.v < d) : Good₀ M₀ := by
  let := hν
  have hx (j) := W.passive_high H v sys raw list (ν := ν) j (by linarith : W.v < d-2)
  apply High.of_powers H (squareCosts μ) v
  intro j
  by_cases ne : j = .clock
  · subst j
    refine ⟨1,?_⟩
    rw [pow_one]
    have a := W.clock H v sys raw list hν le_rfl (by linarith [W.uv])
    have b := High.sum (squareCosts μ) Finset.univ fun k _ =>
      (hx k).smul (squareCosts μ) (P.factor k)
    simp only [P.clock_expansion,_root_.map_sum,map_smul,atHeight_sum,atHeight_smul] at a
    simpa only [sub_add_cancel] using a.add (squareCosts μ) b
  refine ⟨2,?_⟩
  by_cases hs : ∃ k, j = .space (some k)
  · obtain ⟨k,rfl⟩ := hs
    rw [pow_two,mul_apply_eq_comp]
    simpa only [sub_add_cancel] using (W.xx H v sys raw list hν k).add (squareCosts μ) (hx k)
  exact W.none_spatial H v sys raw list hν j (not_exists.mp hs) ne

theorem Trial.preliminary (small : W.v < 1) (low : d ≤ 2+W.u) :
    Good₀ (observe ν σ e (W.slope+1) sys.R.third) := by
  have Hs := (W.space small).1
  have le : d ≤ W.slope+1 := by linarith [W.uv]
  exact (W.raise le).rough H v sys raw list hν (show 2 + W.v < W.slope+1 by linarith)

end QINilpotent.PaperI.Upper
