module

public import QINilpotent.PaperII.Leaf.Slice

/-! For each fixed frame and scale, almost every translated
box satisfies Stokes for the pullback of a smooth form by a Lipschitz map. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℕ} {r : ℝ} {x : E}
    {v : Fin (d+1) → E} {i : Fin (d+1)} {j : Fin (d+1) × Bool}
open Forms
variable [FiniteDimensional ℝ W] {θ : W → Form W d} {f : E → W} {k : ℝ≥0}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsAddHaarMeasure μ] {m : ℕ} {u : Box m → E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem evaluate_cont (h : ContDiff ℝ ∞ θ) (w : Fin d → E) :
    Continuous (fun z : W × (E →L[ℝ] W) => θ z.1 (z.2 ∘ w)) :=
  (smooth_eval (h.comp contDiff_fst) (v := fun (z : W × (E →L[ℝ] W)) i => z.2 (w i))
    (contDiff_pi.mpr fun _ => contDiff_snd.clm_apply contDiff_const)).continuous

theorem side_limit (hf : LipschitzWith k f) (h : ContDiff ℝ ∞ θ)
    (hu : Continuous u) (w : Fin d → E) (a : ℝ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => ∫ t, a * pull (smoothen μ f n) θ (x + u t) w ∂cube m)
      atTop (𝓝 (∫ t, a * pull f θ (x + u t) w ∂cube m)) :=
  sample_limit hf hu ((continuous_const (y := a)).mul (evaluate_cont h w))

theorem lipschitz_stokes (hf : LipschitzWith k f) (h : ContDiff ℝ ∞ θ)
    (r : ℝ) (v : Fin (d+1) → E) :
    ∀ᵐ x ∂μ, flux (pull f θ) x r v =
      ∫ t, r * pull f (extDeriv θ) (x + r • frame v t) v ∂cube (d+1) := by
  have b := ae_all_iff.mpr fun j : Side d => side_limit (μ := μ) hf h
    ((continuous_const (y := r)).smul (offset_cont v j)) (j.1.removeNth v) (orientation j)
  have a := side_limit (μ := μ) hf (ext_smooth h)
    ((continuous_const (y := r)).smul (frame v).continuous) v r
  filter_upwards [a,b] with x hx bx
  have t : Tendsto (fun n => flux (pull (smoothen μ f n) θ) x r v) atTop
      (𝓝 (flux (pull f θ) x r v)) := tendsto_finsetSum _ fun j _ => bx j
  have eq (n) := smooth_stokes (f := smoothen μ f n) (avg_smooth hf.continuous) h x r v
  exact tendsto_nhds_unique (t.congr' (Eventually.of_forall eq)) hx

theorem boundary_zero (hf : LipschitzWith k f) (h : ContDiff ℝ ∞ θ)
    (rank : ∀ᵐ x ∂μ, finrank ℝ (plane f x) ≤ d) (r : ℝ) (v : Fin (d+1) → E) :
    ∀ᵐ x ∂μ, flux (pull f θ) x r v = 0 := by
  filter_upwards [lipschitz_stokes (μ := μ) hf h r v,
    slice (ν := cube (d+1)) rank ((continuous_const (y := r)).smul
      (frame v).continuous).measurable] with x hx kx
  rw [hx]
  apply integral_eq_zero_of_ae
  filter_upwards [kx] with t ht
  exact mul_eq_zero_of_right _ (rank_zero (Nat.lt_succ_of_le ht) _ _)

end QINilpotent.PaperII.Leaf
