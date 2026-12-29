module

public import QINilpotent.PaperI.ReturnDrift.Conclusion

/-! Paper I, Lemma (drift). The positive height s is the exponent a−ε. The drift is a single list-invariant vector independent of the scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified OrthogonalAction)
open PaperII.OrthogonalAction (diff)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)
open scoped CompactlySupported

variable {G L V ι : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {φ ψ : Kernel e} {m : ℕ}
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}
variable [FiniteDimensional ℝ L] [IsProbabilityMeasure μ]
    {K : ℝ≥0∞ → ℝ} {a₀ b k : ℝ} {d : Mode}
variable [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    [IsInvInvariant ν] [IsMulRightInvariant ν] [Fintype ι]
    (H : Stratified e δ i c) (v : Basis ι ℝ V)
    (l : Letters σ e (fun j => i (v j)) a)
    (hf : Continuous f)
    (P : Spatial S) (j : ι) (hs : 0 < s) (hj : s < a j)
    (old : ∀ b : ℝ, a j < b → BoxCost b (sample σ f))
    (err : DefectCost σ S f s)
    (high : High (BoundedSeq μ) (ν.map e.exp.symm) (atHeight s (sampled e ν σ f hf)))

include hν H l P hs hj old err high

theorem drift :
    ∃ x : Hilbert μ, PolyMoments μ x ∧ (∀ g, S.T g x = x) ∧
      ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧ ∀ n : ℕ, ∀ t : ℝ, |t| ≤ (2^n : ℝ)^a j →
        Bound (fun p => K p * (2^n : ℝ)^s) (f (e.exp (t • i (v j))) - t • x) := by
  obtain ⟨m,ht⟩ := high
  obtain ⟨φ,hφ⟩ := profile H (ν.map e.exp.symm) (order c m)
  have p := potential_paid (d := .single) hν hf (old (a j + 1) (by linarith)) ht hs hφ
  have b := residual_difference (d := .single) hν hf ht H l j hφ
  obtain ⟨x,hx⟩ := b.converges (sub_neg.mpr hj)
  have t := b.tail (sub_neg.mpr hj) hx
  have fixed := joint H v (speed_fixed_line hf err P (stratifiedLaw H) l old hj hx t)
  exact ⟨x,slope_poly hf (stratifiedLaw H) old t,fixed,drift_error hf err P
    (stratifiedLaw H) l j fixed (φ := φ) ((weight_mass hν φ).trans hφ.unit) p t⟩

theorem drift_power :
    ∃ x : Hilbert μ, PolyMoments μ x ∧ (∀ g, S.T g x = x) ∧
      ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧ ∀ R : ℝ, 1 ≤ R → ∀ t : ℝ, |t| ≤ R →
        Bound (fun p => K p * R^(s/a j)) (f (e.exp (t • i (v j))) - t • x) := by
  obtain ⟨x,hx,b,K,hK,r⟩ := drift hν H v l hf P j hs hj old err high
  exact ⟨x,hx,b,round_signed (F := fun t => f (e.exp (t • i (v j))) - t • x)
    (l.positive j) hs hK r⟩

end QINilpotent.PaperI.Returns
