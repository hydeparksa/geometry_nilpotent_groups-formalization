module

public import QINilpotent.PaperI.UpperLengths.Feasible

/-! Closedness gives a least feasible parameter. This does not require attaining any infimum of powers. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {ι κ Λ : Type} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {τ : U →ₗ[ℝ] Dual ℝ U} [Fintype ι] [DecidableEq ι] {A : Diagonal T ι}
variable {P : Plan A τ κ Λ} {γ δ t b c : ℝ}
variable {r : Dual ℝ U → Axis ι κ Λ → ℝ}
variable (h : Initial P r γ) (m : Margin γ δ) (k : Range δ t)

omit [Fintype ι] [DecidableEq ι] in
theorem scale_continuous (δ : ℝ) (j : Axis ι κ Λ) : Continuous (fun t => scale δ t j) := by
  cases j <;> simp only [scale,topLen,botLen] <;> fun_prop

omit [Fintype ι] [DecidableEq ι] in
theorem within_closed (r : Dual ℝ U → Axis ι κ Λ → ℝ) (δ : ℝ)
    (l : Dual ℝ U) {f : ℝ → ℝ} (hf : Continuous f) :
    IsClosed {t | Within r δ t l (f t)} := by
  unfold Within
  rw [ofPred_forall]
  exact isClosed_iInter fun j => isClosed_le ((scale_continuous δ j).mul continuous_const) hf

theorem budget_closed (P : Plan A τ κ Λ) (r : Dual ℝ U → Axis ι κ Λ → ℝ) (δ : ℝ) :
    IsClosed {t | Budget P r δ t} := by
  have eq : {t | Budget P r δ t} = {t | bottom P ≤ t} ∩
      {t | ∀ i, Within r δ t (A.x i) t} ∩
      {t | ∀ i, Within r δ t (A.p i) t} ∩
      {t | ∀ i, Within r δ t (τ.flip (P.big i)) (2+t-topLen δ t)} ∩
      {t | ∀ i, Within r δ t (τ.flip (P.small i)) (2+t-botLen δ t)} ∩
      {t | ∀ i, A.p i P.y ≠ 0 → 4 * r (A.x i) .clock ≤ t} := by
    ext t
    exact ⟨fun (b : Budget P r δ t) => ⟨⟨⟨⟨⟨b.floor,b.regular⟩,b.passive⟩,b.upper⟩,b.lower⟩,b.support⟩,
      fun ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ => ⟨a,b,c,d,e,f⟩⟩
  rw [eq]
  simp only [ofPred_forall]
  refine (((((isClosed_le continuous_const continuous_id').inter ?_).inter ?_).inter ?_).inter ?_).inter ?_
  · exact isClosed_iInter fun i => within_closed r δ (A.x i) continuous_id'
  · exact isClosed_iInter fun i => within_closed r δ (A.p i) continuous_id'
  · exact isClosed_iInter fun i => within_closed r δ (τ.flip (P.big i))
      (f := fun t => 2+t-topLen δ t) (by unfold topLen; fun_prop)
  · exact isClosed_iInter fun i => within_closed r δ (τ.flip (P.small i))
      (f := fun t => 2+t-botLen δ t) (by unfold botLen; fun_prop)
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_const continuous_id'

include h m in
theorem Initial.minimum : ∃ t, Range δ t ∧ Budget P r δ t ∧ ∀ u, Budget P r δ u → t ≤ u := by
  let E := {t | Budget P r δ t}
  have bd : BddBelow E := ⟨0,fun _ e => Budget.nonneg e⟩
  have ht : Budget P r δ (sInf E) :=
    (budget_closed P r δ).csInf_mem ⟨_,h.feasible m⟩ bd
  exact ⟨_,⟨ht.nonneg,csInf_le bd (h.feasible m)⟩,ht,fun _ => csInf_le bd⟩

end QINilpotent.PaperI.Upper
