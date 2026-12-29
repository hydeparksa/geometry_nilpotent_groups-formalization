module

public import QINilpotent.PaperI.AuditDrift.High
public import QINilpotent.PaperI.AuditDrift.Perturb
public import QINilpotent.PaperI.ReturnDrift.Theorem

/-! Paper I §4, le:drift without continuity of the increment. It is enough for the integrals in the bounded tests to be defined. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)

variable {G L V ι : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [FiniteDimensional ℝ L] [IsProbabilityMeasure μ]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    [IsInvInvariant ν] [IsMulRightInvariant ν] [Fintype ι]
    (H : Stratified e δ i c) (v : Basis ι ℝ V)
    (l : Letters σ e (fun j => i (v j)) a)
    (P : Spatial S) (j : ι) (hs : 0 < s) (hj : s < a j)
    (old : ∀ b : ℝ, a j < b → BoxCost b (sample σ f))
    (err : DefectCost σ S f s)
    {m : ℕ}
    (int : ∀ φ : Kernel e, Cancels (ν.map e.exp.symm) m φ →
      ∀ n, Integrable (fun y => φ.val y • sample σ f n y) ν)
    (high : Uniform.Outside μ false (ν.map e.exp.symm) m
      (fun (φ : Kernel e) n o => reading ν σ s f φ n o))

include hν H l P hs hj old err int high in
theorem le_drift :
    ∃ x : Hilbert μ, PolyMoments μ x ∧ (∀ g, S.T g x = x) ∧
      ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧ ∀ n : ℕ, ∀ t : ℝ, |t| ≤ (2^n : ℝ)^a j →
        Bound (fun p => K p * (2^n : ℝ)^s) (f (e.exp (t • i (v j))) - t • x) := by
  obtain ⟨F,hF,u⟩ := continuous_approx e f
  obtain ⟨C,ρ,h⟩ := l.shrinks H v
  have d := cost_approx h hs.le P (old (a j + 1) (by linarith)) err u
  obtain ⟨x,hx,z,K,hK,r⟩ := drift hν H v l hF P j hs hj
    (fun b hb => old_approx d (old b hb) (hj.trans hb).le)
    (defect_approx P d err) (high_approx hν d hF int high)
  exact ⟨x,hx,z,error_line l j x d hK r⟩

end QINilpotent.PaperI.Returns
