module

public import Mathlib.Analysis.Complex.Conformal
public import QINilpotent.PaperII.ShortDifference.Doubling

/-! The inhomogeneous Cauchy–Riemann equation tested by finite differences. No polynomial primitive or choice of representatives is required. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Complex
variable {f g : ℂ → ℂ} {n m : ℕ} {u z : ℂ}

def Twisted (f g : ℂ → ℂ) : Prop :=
  ∀ z, ∃ B : ℂ →L[ℝ] ℂ, HasFDerivAt f B z ∧ B I - I • B 1 = g z

theorem Twisted.steps (h : Twisted f g) (u : ℂ) (k : ℕ) :
    Twisted (step u k f) (step u k g) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro z
    obtain ⟨A,p,a⟩ := ih (z+u)
    obtain ⟨B,q,b⟩ := ih z
    have d := p.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).add_const u)
    refine ⟨A-B,?_,?_⟩
    · simpa only [step,ContinuousLinearMap.comp_id,Function.comp_def,id_eq,Pi.sub_def] using!
        d.sub q
    change A I - B I - I • (A 1 - B 1) = _
    rw [step_succ,← a,← b,smul_sub]
    abel

theorem Twisted.holomorphic (h : Twisted f g) (t : ∀ z, g z = 0) : Differentiable ℂ f := by
  intro z
  obtain ⟨A,p,a⟩ := h z
  refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨p.differentiableAt,?_⟩
  rw [p.fderiv]
  exact sub_eq_zero.mp (a.trans (t z))

theorem Growth.bounded_degree (h : Growth n f) (m : ℕ)
    (b : ∀ u z, step u (n+1+m) f z = 0) : ∀ u z, step u (n+1) f z = 0 := by
  induction m with
  | zero => exact b
  | succ m ih => exact ih (h.descend b (by omega))

theorem Twisted.polynomial (h : Twisted f g) (k : Growth n f)
    (b : ∀ u z, step u m g z = 0) : ∀ u z, step u (n+1) f z = 0 := by
  apply k.bounded_degree m
  intro u z
  rw [Nat.add_comm,step_add]
  exact (k.steps u m).entire ((h.steps u m).holomorphic (b u)) u z

end QINilpotent.PaperII.Short
