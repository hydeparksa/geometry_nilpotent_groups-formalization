module

public import QINilpotent.PaperI.ReturnFixed.Limit

/-! Centring and skewness identify the invariant limit. The residual is recovered by summing from above. -/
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
    (add : ∀ g h, f (g*h) = f g + S.T g (f h)) (old : BoxCost k (sample σ f))
    (test : Tested (d.space μ) (ν.map e.exp.symm) m
      (atHeight s (sampled e ν σ f hf)))

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [MeasurableSpace L]
    [BorelSpace L] [MeasurableSpace G] [BorelSpace G] [IsProbabilityMeasure μ] in
theorem orthogonal_limit {v : L} {u z : ℕ → Hilbert μ}
    (h : ∀ n, Generator S e v (u n) (y - z n))
    (hx : Tendsto z atTop (𝓝 x)) (hfix : ∀ g, S.T g x = x) (hcen : ⟪y,x⟫ = 0) : x = 0 := by
  have b : Generator S e v x 0 := by
    unfold Generator
    simp_rw [hfix]
    exact hasDerivAt_const _ _
  have p (n : ℕ) : ⟪z n,x⟫ = 0 := by
    have r := (h n).skew b
    simpa only [inner_sub_left,hcen,zero_sub,inner_zero_right,neg_zero,neg_eq_zero] using r
  have t := hx.inner (𝕜 := ℝ) (tendsto_const_nhds (x := x))
  simp_rw [p] at t
  exact inner_self_eq_zero.mp (tendsto_nhds_unique t tendsto_const_nhds)

include H l add old hν test

theorem residual_paid (h : Profile (ν.map e.exp.symm) (order c m) φ)
    (j : ι) (hj : s < a j) (hα : HasDerivAt (fun t : ℝ => f (e.exp (t • i (v j)))) y 0)
    (centred : ∀ x, (∀ g, S.T g x = x) → ⟪y,x⟫ = 0) :
    Paid d (s-a j) (residual ν σ hf (stratifiedLaw H) (i (v j)) (a j) φ) := by
  have q := sub_neg.mpr hj
  have a := residual_difference hν hf test H l j h
  obtain ⟨x,hx⟩ := a.converges q
  have hm := OrthogonalAction.integral_diff ν (stratifiedLaw H) φ (i (v j))
  have b := joint H v (limit_line l hf (stratifiedLaw H) add old hm (s := _) hx)
  have gen := generator_potential l hf (stratifiedLaw H) add j
    (φ := φ) ((weight_mass hν φ).trans h.unit) hα
  have zero := orthogonal_limit gen hx b (centred x b)
  simpa only [zero,sub_zero] using a.tail q hx

end QINilpotent.PaperI.Returns
