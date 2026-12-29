module

public import QINilpotent.PaperI.EstimateOperator.Action

/-! Invariance, homogeneity and convolution identities for evaluated
differential operators. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

namespace Operator
open FreeAlgebra (lift lift_ι_apply)
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c) {ι : Type*} (X : ι → L)

theorem natural {B : L →L[ℝ] L} (h : PreservesLaw e B)
    (P : Operator ι) {f g : 𝓢(L, ℝ)} {a : ℝ} (eq : ∀ x, f x = a * g (B x)) :
    ∀ x, onS C X P f x = a * onS C (B ∘ X) P g (B x) := by
  induction P using FreeAlgebra.induction generalizing f g with
  | grade0 t =>
    intro x
    rw [AlgHom.commutes,AlgHom.commutes,Algebra.algebraMap_eq_smul_one]
    change t * f x = a * (t * g (B x))
    rw [eq,mul_left_comm]
  | grade1 i =>
    intro x
    rw [onS_letter,onS_letter]
    exact leftS_natural C h eq _ _
  | mul P Q ih jh =>
    intro x
    rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp]
    exact ih (jh eq) x
  | add P Q ih jh =>
    intro x
    simp only [map_add,add_apply,ih eq,jh eq,mul_add]

theorem onS_dilate (A : GradedScale e) {a : ι → ℕ}
    (hX : ∀ i r, A.act r (X i) = r^a i • X i) (r : ℝ) (P : Operator ι) :
    onS C (A.act r ∘ X) P = onS C X (dilate a r P) := by
  have eq : onS C (A.act r ∘ X) = (onS C X).comp (dilate a r) := by
    apply FreeAlgebra.hom_ext
    funext i
    simp only [Function.comp_apply]
    rw [onS_letter,Function.comp_apply,hX,AlgHom.comp_apply,dilate_letter,map_smul,onS_letter]
    exact ContinuousLinearMap.ext fun f => leftS_smul C _ _ _
  rw [eq]
  rfl

theorem Weighted.homogeneous (A : GradedScale e) {a : ι → ℕ}
    (hX : ∀ i r, A.act r (X i) = r^a i • X i)
    {d : ℕ} {P : Operator ι} (h : Weighted a d P) :
    HomogeneousS A d (onS C X P) := by
  intro r hr f
  ext x
  have law : PreservesLaw e (A.act r⁻¹) := A.product _
  rw [natural C X law P (A.push_apply hr f) x,onS_dilate C X A hX,h r⁻¹,
    map_smul,inv_pow]
  change _ * ((r^d)⁻¹ * onS C X P f _) = (r^d)⁻¹ * A.push hr (onS C X P f) x
  rw [A.push_apply,mul_left_comm]

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]

theorem convolution (P : Operator ι) (f g : 𝓢(L, ℝ)) :
    onS C X P (convS C ν f g) = convS C ν f (onS C X P g) := by
  induction P using FreeAlgebra.induction generalizing g with
  | grade0 t =>
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one]
    exact (convS_smul C ν t f g).symm
  | grade1 i => rw [onS_letter,leftS_conv]
  | mul P Q ih jh =>
    rw [map_mul,mul_apply_eq_comp,jh,ih,mul_apply_eq_comp]
  | add P Q ih jh => rw [map_add,add_apply,ih,jh,add_apply,convS_add]

end Operator

end QINilpotent.PaperI.Estimates
