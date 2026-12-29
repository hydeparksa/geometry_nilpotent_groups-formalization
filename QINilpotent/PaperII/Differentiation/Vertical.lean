module

public import QINilpotent.PaperII.Carnot.Horizontal
public import QINilpotent.PaperII.Shared.CurveVelocity

/-! A curve with linear radial growth and zero projection has zero
logarithmic derivative at the identity. No regularity away from
the point in question is required. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified
open NNReal

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)

theorem sum_layers (x : L) : ∑ j ∈ Finset.range c, H.layer j x = x := by
  induction x using H.layer_induction with
  | mem j x hx =>
    by_cases hj : j < c
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)
        (fun k _ h => H.layer_zero h.symm hx),H.layer_eq hx]
    · rw [H.higher_zero (le_of_not_gt hj),Submodule.mem_bot] at hx
      simp [hx]
  | zero => simp
  | add x y a b => simp only [map_add,Finset.sum_add_distrib,a,b]

variable [FiniteDimensional ℝ L] [LocallyCompactSpace G] {K : ℝ≥0}

theorem vertical {w : ℝ → G} {s : ℝ} (unit : w s = 1)
    (bound : ∀ t, dist (w t) (w s) ≤ (K : ℝ) * dist t s)
    (flat : ∀ t, H.horizontal.p (w t) = 0) :
    HasDerivAt (fun t => e.exp.symm (w t)) 0 s := by
  have hd (j : ℕ) (_ : j ∈ Finset.range c) :
      HasDerivAt (fun t => H.layer j (e.exp.symm (w t))) 0 s := by
    cases j with
    | zero =>
      have hz (t : ℝ) : H.layer 0 (e.exp.symm (w t)) = 0 := by
        rw [← H.incl_first,show H.first (e.exp.symm (w t)) = 0 from flat t,map_zero]
      simp only [hz]
      exact hasDerivAt_const _ _
    | succ j =>
      apply vertical_derivative (K := K) (j := j) (D := D) (f := fun g => H.layer (j+1) (e.exp.symm g))
        ((H.layer _).continuous_of_finiteDimensional.comp e.exp.symm.continuous) _ _ bound unit
      · rw [← e.zero,e.exp.symm_apply_apply,map_zero]
      · intro r hr g
        rw [log_scale hr,H.layer_scale _ hr]
  simpa only [H.sum_layers,Finset.sum_const_zero] using! HasDerivAt.fun_sum hd

end QINilpotent.PaperII.Stratified
