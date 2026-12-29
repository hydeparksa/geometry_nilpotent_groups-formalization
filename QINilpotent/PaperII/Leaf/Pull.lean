module

public import QINilpotent.PaperII.Leaf.Stokes
public import QINilpotent.PaperII.Leaf.Smooth

/-! Pullback along a Lipschitz map at points of differentiability.
The codimension in the source is arbitrary. -/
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

noncomputable def pull (f : E → W) (θ : W → Form W d) (x : E) :=
  (θ (f x)).compContinuousLinearMap (fderiv ℝ f x)

theorem pull_smooth [FiniteDimensional ℝ E] (hf : ContDiff ℝ ∞ f) (h : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (pull f θ) := by
  apply smooth_of_eval
  intro w
  exact smooth_eval (h.comp hf) (v := fun x j => fderiv ℝ f x (w j))
    (contDiff_pi.mpr fun _ => (hf.fderiv_right (by simp)).clm_apply contDiff_const)

omit [FiniteDimensional ℝ W] in
theorem ext_smooth (h : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (extDeriv θ) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ W ℝ).contDiff.comp
    (h.fderiv_right (by simp))

theorem smooth_stokes [FiniteDimensional ℝ E] (hf : ContDiff ℝ ∞ f) (h : ContDiff ℝ ∞ θ)
    (x : E) (r : ℝ) (v : Fin (d+1) → E) :
    flux (pull f θ) x r v = ∫ t, r * pull f (extDeriv θ) (x + r • frame v t) v ∂cube (d+1) := by
  rw [stokes (pull_smooth hf h)]
  have eq (z : E) : extDeriv (pull f θ) z = pull f (extDeriv θ) z :=
    extDeriv_pullback (h.differentiable (by simp) _) hf.contDiffAt (by simp)
  simp_rw [eq]

omit [FiniteDimensional ℝ W] in
theorem minor_independent {w : Fin d → E} (h : pull f θ x w ≠ 0) :
    LinearIndependent ℝ (fderiv ℝ f x ∘ w) := by
  by_contra n
  exact h ((θ (f x)).toAlternatingMap.map_linearDependent _ n)

theorem rank_lower {w : Fin d → E} (h : pull f θ x w ≠ 0) :
    d ≤ finrank ℝ (plane f x) := by
  have b : LinearIndependent ℝ ((fderiv ℝ f x).toLinearMap.rangeRestrict ∘ w) :=
    LinearIndependent.of_comp (plane f x).subtype (minor_independent h)
  simpa only [Fintype.card_fin] using b.fintype_card_le_finrank

theorem rank_zero (h : finrank ℝ (plane f x) < d) (θ : W → Form W d) (w : Fin d → E) :
    pull f θ x w = 0 := by
  by_contra n
  exact h.not_ge (rank_lower n)

end QINilpotent.PaperII.Leaf
