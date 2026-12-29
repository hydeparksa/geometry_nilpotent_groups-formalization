module

public import QINilpotent.PaperI.ReturnSeries.Low

/-! The same reproducing kernel may also serve as the approximate identity. Two divergence decompositions give convergence of the potential with polynomial moment bounds. -/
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
    (vel : ∀ j, Areas.Velocity e S (i (v j)) f (α j))
    (centred : ∀ j, α j ∈ (Space.fixed S ⊤).Wᗮ)
    (hS : S.Strong) (P : Spatial S)
    (test : Tested (Square μ) (ν.map e.exp.symm) m (sampled e ν σ f hf))

include hν H l add hS P test

theorem increment_series (h : Profile (ν.map e.exp.symm) (order c m) φ) :
    Summable (fun n => sampled e ν σ f hf n (adjacent σ φ)) ∧
      PolyMoments μ (∑' n, sampled e ν σ f hf n (adjacent σ φ) : Hilbert μ) := by
  obtain ⟨_,_,hσ⟩ := l.shrinks H v
  have ha := adjacent_high hν σ h
  have hp := (h.resize σ (-1)).difference h
  have hm : (∫ g, (adjacent σ φ).val g ∂ν) = 0 :=
    weight_cancel hν (ha.mono (by unfold order; omega))
  have he : (∫ g, φ.val g ∂ν) = 1 := (weight_mass hν φ).trans h.unit
  have t : c*((m+1)-1)+1+1 ≤ order c m := by simp [order]
  have z : c*(1-1)+1+1 ≤ order c m := by simp [order]; omega
  obtain ⟨u,hu,eu⟩ := (ha.mono t).right (m := m+1) H v
  obtain ⟨w,hw,ew⟩ := (hp.mono z).right (m := 1) H v
  have low := initial_series l hS (stratifiedLaw H) hf add P hν hσ φ
    (k := u) (fun j => weight_cancel hν ((hu j).mono (by omega))) eu
    (fun j => Areas.tested_at test ((hu j).mono (by omega)))
  have high := finer_series l hS (stratifiedLaw H) hf add P hν hσ
    (k := w) (fun j => weight_cancel hν (hw j)) ew hm
    (fun j => Areas.tested_at test (adjacent_derivative hν σ H (i (v j)) h))
  apply (low.add high).limit
  intro n
  have b := dual_limit hσ hS he (sampled e ν σ f hf n (adjacent σ φ)) n
  exact b.congr' (Eventually.of_forall fun m => dual_telescope ν σ hS hν φ m n _)

include old in
theorem potential_limit (h : Profile (ν.map e.exp.symm) (order c m) φ) :
    ∃ x : Hilbert μ, PolyMoments μ x ∧ Tendsto (potential ν σ hf φ) atTop (𝓝 x) := by
  have b := increment_series hν H v l hf add hS P test h
  simp_rw [← potential_sub hν hf σ] at b
  let p := potential ν σ hf φ
  have hp : PolyMoments μ (p 0) := by
    simpa only [p,potential,neg_one_smul] using ((sampled_cost ν hf old φ).scale (-1)).poly 0
  refine ⟨_,((Bound.of_poly b.2).add (Bound.of_poly hp)).poly
    (b.2.allowance.add hp.allowance),?_⟩
  simpa only [p,Finset.sum_range_sub,sub_add_cancel] using b.1.hasSum.tendsto_sum_nat.add_const (p 0)

end QINilpotent.PaperI.Returns
