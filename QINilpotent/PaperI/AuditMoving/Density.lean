module

public import QINilpotent.PaperI.AuditMoving.Variation

/-! Lift a smooth compact density through a surjective linear map by placing a normalised bump along its kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving.Perturbation
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Measure Metric
open scoped ContDiff

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {A : ℕ → E →L[ℝ] V} {p : E →L[ℝ] V}

theorem split (onto : Function.Surjective p) :
    ∃ B : (V × p.ker) ≃L[ℝ] E, ∀ z, p (B z) = z.1 := by
  obtain ⟨s,hs⟩ := p.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have sec (x : V) : p (s x) = x := LinearMap.congr_fun hs x
  let R : V × p.ker →ₗ[ℝ] E := s.coprod p.ker.subtype
  have eq (z : V × p.ker) : p (R z) = z.1 := by
    change p (s z.1 + z.2.val) = z.1
    rw [map_add,sec,show p z.2.val = 0 from z.2.property,add_zero]
  have inj : Function.Injective R := by
    intro x y he
    have q : x.1 = y.1 := by rw [← eq x,← eq y,he]
    change s x.1 + x.2.val = s y.1 + y.2.val at he
    rw [q] at he
    exact Prod.ext q (Subtype.ext (add_left_cancel he))
  have sur : Function.Surjective R := by
    intro x
    exact ⟨(p x,⟨x - s (p x),by change p (x - s (p x)) = 0; rw [map_sub,sec,sub_self]⟩),
      add_sub_cancel _ _⟩
  exact ⟨(LinearEquiv.ofBijective R ⟨inj,sur⟩).toContinuousLinearEquiv,eq⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ V] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem supported_prod {φ : V → ℝ} {ψ : E → ℝ}
    (a : HasCompactSupport φ) (b : HasCompactSupport ψ) :
    HasCompactSupport (fun z : V × E => φ z.1 * ψ z.2) := by
  apply IsCompact.of_isClosed_subset (IsCompact.prod a b) (isClosed_tsupport _)
  apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
  intro z hz
  have t : φ z.1 * ψ z.2 ≠ 0 := hz
  exact ⟨subset_tsupport _ ((mul_ne_zero_iff.mp t).1),subset_tsupport _ ((mul_ne_zero_iff.mp t).2)⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V]
    (σ₀ : Measure V) [IsAddHaarMeasure σ₀]

theorem density (onto : Function.Surjective p)
    {φ : V → ℝ} (sm : ContDiff ℝ ∞ φ) (co : HasCompactSupport φ) :
    ∃ (ν : Measure E) (ψ : E → ℝ), IsAddHaarMeasure ν ∧
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      ∀ f : V → ℝ, Continuous f → (∫ x, ψ x * f (p x) ∂ν) = ∫ y, φ y * f y ∂σ₀ := by
  obtain ⟨B,hB⟩ := split onto
  let η : Measure p.ker := Measure.addHaar
  have : IsAddHaarMeasure η := inferInstanceAs (IsAddHaarMeasure (Measure.addHaar : Measure p.ker))
  let χ : ContDiffBump (0 : p.ker) := ⟨1,2,zero_lt_one,by norm_num⟩
  let F (z : V × p.ker) := φ z.1 * χ.normed η z.2
  have a : ContDiff ℝ ∞ F :=
    (sm.comp contDiff_fst).mul (χ.contDiff_normed.comp contDiff_snd)
  have b : HasCompactSupport F := supported_prod co χ.hasCompactSupport_normed
  let ν := (σ₀.prod η).map B
  have hm : IsAddHaarMeasure ν :=
    (σ₀.prod η).isAddHaarMeasure_map B.toLinearEquiv.toLinearMap.toAddMonoidHom
      B.continuous B.surjective B.toHomeomorph.isClosedEmbedding.tendsto_cocompact
  refine ⟨ν,F ∘ B.symm,hm,a.comp B.symm.contDiff,b.comp_homeomorph B.symm.toHomeomorph,?_⟩
  intro f hf
  unfold ν
  rw [integral_map B.continuous.aemeasurable
    (show Continuous (fun x => (F ∘ B.symm) x * f (p x)) from
      (a.continuous.comp B.symm.continuous).mul (hf.comp p.continuous)).aestronglyMeasurable]
  simp only [Function.comp_apply,B.symm_apply_apply,hB,F,mul_right_comm (φ _) (χ.normed η _)]
  rw [integral_prod_mul (fun x => φ x * f x) (χ.normed η),χ.integral_normed,mul_one]

end QINilpotent.PaperI.Moving.Perturbation
