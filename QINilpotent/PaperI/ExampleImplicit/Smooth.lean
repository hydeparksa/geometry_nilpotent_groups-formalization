module

public import QINilpotent.PaperI.ExampleImplicit.Base

/-! A strict contraction has invertible linearised fixed point equation. Smooth dependence follows from the implicit function theorem. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Implicit
open Module Set Filter Topology
open scoped ContDiff
open scoped NNReal
variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

theorem eq {f : E → E} (h : Small f) : f (point f) = point f := by
  rw [point,dite_eq_left h]
  exact h.choose_spec.fixedPoint_isFixedPt

theorem unique {f : E → E} (h : Small f) {x : E} (hx : f x = x) : point f = x :=
  h.choose_spec.fixedPoint_unique' (eq h) hx

theorem invertible {f : E → E} (h : Small f) (x : E) :
    (ContinuousLinearMap.id ℝ E - fderiv ℝ f x).IsInvertible := by
  let L := ContinuousLinearMap.id ℝ E - fderiv ℝ f x
  have inj : Function.Injective L.toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro z hz
    change z - fderiv ℝ f x z = 0 at hz
    by_contra ht
    have d := (fderiv ℝ f x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ h.choose_spec.2) z
    rw [← sub_eq_zero.mp hz] at d
    exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr ht)
      (show (h.choose:ℝ) < 1 from h.choose_spec.1)).not_ge d
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap
    ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv,rfl⟩

theorem smooth {f : P → E → E} {p : P}
    (h : ∀ᶠ u in 𝓝 p, Small (f u))
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (p,point (f p))) :
    ContDiffAt ℝ ∞ (fun u => point (f u)) p := by
  let q := point (f p)
  let F : P × E → E := fun u => u.2 - f u.1 u.2
  have hs : ContDiffAt ℝ ∞ F (p,q) := contDiffAt_snd.sub hf
  have hi : HasFDerivAt (fun x : E => (p,x)) (ContinuousLinearMap.inr ℝ P E) q :=
    (hasFDerivAt_const (𝕜 := ℝ) p q).prodMk (hasFDerivAt_id _)
  have he : fderiv ℝ F (p,q) ∘L ContinuousLinearMap.inr ℝ P E =
      ContinuousLinearMap.id ℝ E - fderiv ℝ (f p) q := by
    have h₀ := (hs.differentiableAt (by simp)).hasFDerivAt.comp q hi
    have h₁ : DifferentiableAt ℝ (f p) q :=
      (hf.differentiableAt (by simp)).comp q hi.differentiableAt
    exact h₀.unique ((hasFDerivAt_id _).sub h₁.hasFDerivAt)
  have inv : (fderiv ℝ F (p,q) ∘L ContinuousLinearMap.inr ℝ P E).IsInvertible := by
    rw [he]
    exact invertible h.self_of_nhds _
  have hn : (∞:ℕ∞ω) ≠ 0 := by simp
  refine (hs.contDiffAt_implicitFunction hn inv).congr_of_eventuallyEq ?_
  filter_upwards [h,hs.eventually_apply_implicitFunction hn inv] with u hu heu
  apply unique hu
  have ht : F (p,q) = 0 := sub_eq_zero.mpr (eq h.self_of_nhds).symm
  exact (sub_eq_zero.mp (heu.trans ht)).symm

end QINilpotent.PaperI.Examples.Implicit
