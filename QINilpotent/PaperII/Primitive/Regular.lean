module

public import QINilpotent.PaperII.Plane.Conclusion
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! Basic calculus for complex-valued locally Lipschitz
functions on the real plane. Work on compact sets by extending
the real and imaginary parts separately. -/
@[expose] public section
namespace QINilpotent.PaperII.Primitive
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Plane

variable {p q f g h : ℂ → ℂ} {a b χ : ℂ → ℝ} {x y z u v : ℂ} {s : Set ℂ}
    {A : ℂ → ℂ →L[ℝ] ℂ} {φ : ContDiffBump (0 : ℂ)} {r t : ℝ} {k l : ℝ≥0}

theorem coordinates (p : ℂ → ℂ) : (fun x => (↑(p x).re : ℂ) + ↑(p x).im * I) = p :=
  funext fun x => re_add_im (p x)

theorem ae_diff (l : LocallyLipschitz p) : ∀ᵐ x, DifferentiableAt ℝ p x := by
  filter_upwards [Leaf.ae_diff (reCLM.lipschitzWith.locallyLipschitz.comp l),
    Leaf.ae_diff (imCLM.lipschitzWith.locallyLipschitz.comp l)] with x w z
  rw [← coordinates p]
  exact ((ofRealCLM.differentiableAt.comp _ w).add
    ((ofRealCLM.differentiableAt.comp _ z).mul_const I))

theorem extend (l : LocallyLipschitz p) (c : IsCompact s) :
    ∃ (q : ℂ → ℂ) (k : ℝ≥0), LipschitzWith k q ∧ ∀ x ∈ s, p =ᶠ[𝓝 x] q := by
  obtain ⟨a,k,m,u⟩ := Leaf.extend_near (reCLM.lipschitzWith.locallyLipschitz.comp l) c
  obtain ⟨b,t,n,w⟩ := Leaf.extend_near (imCLM.lipschitzWith.locallyLipschitz.comp l) c
  let B := I • ofRealCLM
  refine ⟨_,_,(ofRealCLM.lipschitzWith.comp m).add (B.lipschitzWith.comp n),fun x h => ?_⟩
  filter_upwards [u x h,w x h] with z d r
  change p z = ↑(a z) + I * ↑(b z)
  rw [← d,← r,mul_comm]
  exact (re_add_im _).symm

theorem product (l : LocallyLipschitz p) (b : LocallyLipschitz q) :
    LocallyLipschitz (fun x => p x * q x) :=
  (show ContDiff ℝ 1 (fun t : ℂ × ℂ => t.1 * t.2) by fun_prop).locallyLipschitz.comp (l.prodMk b)

theorem local_diff (l : LocallyLipschitz q) : LocallyIntegrable (fderiv ℝ q) volume := by
  refine locallyIntegrable_iff.mpr fun K h => ?_
  obtain ⟨g,k,b,w⟩ := extend l h
  refine ((Leaf.local_diff b).integrableOn_isCompact h).congr ?_
  filter_upwards [ae_restrict_mem h.measurableSet] with x m using (w x m).fderiv_eq.symm

end QINilpotent.PaperII.Primitive
