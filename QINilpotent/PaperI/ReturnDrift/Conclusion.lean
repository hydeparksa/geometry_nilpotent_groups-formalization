module

public import QINilpotent.PaperI.ReturnDrift.Integrate

/-! Recover the physical increment from the smoothed position, and retain the polynomial moments of the limiting slope. -/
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
variable (hf : Continuous f) (err : DefectCost σ S f s) (P : Spatial S)
variable [IsInvInvariant ν] (law : smoothLaw e)
    (l : Letters σ e w a) {v : L}
    (old : ∀ b : ℝ, a₀ < b → BoxCost b (sample σ f))

include old in
omit [IsInvInvariant ν] in
theorem slope_poly {v : L}
    (h : Paid .single s (fun n => residual ν σ hf law v a₀ φ n - x)) :
    PolyMoments μ x := by
  let y := residual ν σ hf law v a₀ φ 0
  have b : PolyMoments μ y := by
    have d := (sampled_cost ν hf (old (a₀+1) (by linarith)) (diff law v φ)).lowered a₀
    exact d.poly 0
  have c : PolyMoments μ (y - x) := h.poly 0
  have t := ((Bound.of_poly b).sub (Bound.of_poly c)).poly (b.allowance.add c.allowance)
  rwa [sub_sub_cancel] at t

include l err P in
theorem drift_error [IsMulRightInvariant ν]
    (j : ι) (hfix : ∀ g, S.T g x = x) (hm : ∫ y, φ.val y ∂ν = 1)
    (p : Paid .single s (potential ν σ hf φ))
    (h : Paid .single (s-a j) (fun n => residual ν σ hf law (w j) (a j) φ n - x)) :
    ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧ ∀ n : ℕ, ∀ t : ℝ, |t| ≤ (2^n : ℝ)^a j →
      Bound (fun u => K u * (2^n : ℝ)^s) (f (e.exp (t • w j)) - t • x) := by
  have E := position_box hf err P hm p
  obtain ⟨A,hA,b⟩ := line_box (F := fun n g => smoothAt ν σ f n g φ - f g) l j 1 E
  simp only [one_mul] at b
  obtain ⟨B,hB,c⟩ := integrated_slope hf err P law l j hfix h
  obtain ⟨C,hC,d⟩ := p.bounds
  refine ⟨_,(hB.add hA).add hC,fun n t ht => ?_⟩
  have z := ((c n t ht).sub (b n t ht)).sub (d n)
  have he (X Y Z W : Hilbert μ) : X - Y - Z - (X - W) - (-Z) = W - Y := by abel
  simp only [potential,he] at z
  exact z.mono fun _ => by rw [add_mul,add_mul]

end QINilpotent.PaperI.Returns
