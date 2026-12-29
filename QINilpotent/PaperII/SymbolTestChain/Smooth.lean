module

public import QINilpotent.PaperII.SymbolTestChain.Cap

/-! Algebraic rules for smooth coefficient fields in the left frame. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n j : ℕ} {x y : L} {ξ η : L →L[ℝ] ℝ}
    {C : Chain L n} {B : Chain L (n+1)} {u : Fin n → L}
variable {G V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {u₁ u₂ : G → Form L n}

theorem smooth_exterior (H : Stratified e D i c) (h : smooth e u₁) :
    smooth e (exterior e u₁) := by
  let T : (L →L[ℝ] Form L n) →L[ℝ] Form L (n+1) :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ L ℝ
  have a : smooth e (fun x => alt (gradient e u₁ x)) := by
    change ContDiff ℝ ∞ ((T : _ → _) ∘ (gradient e u₁ ∘ e.exp))
    exact T.contDiff.comp (h.gradient H.smooth)
  have f : smooth e (fun x => ce e (u₁ x)) :=
    (differential H n).toContinuousLinearMap.contDiff.comp h
  rw [show exterior e u₁ = _ from funext (Forms.split H h)]
  exact ContDiff.add a f

theorem exterior_add (H : Stratified e D i c) (a : smooth e u₁) (b : smooth e u₂) :
    exterior e (u₁+u₂) = exterior e u₁ + exterior e u₂ := by
  funext x
  have eq : chart e (u₁+u₂) = chart e u₁ + chart e u₂ := rfl
  simp only [Pi.add_apply,exterior,eq,extDeriv_add
    ((smooth_chart H a).differentiable (by simp) _)
    ((smooth_chart H b).differentiable (by simp) _)]
  rfl

theorem exterior_sub (H : Stratified e D i c) (a : smooth e u₁) (b : smooth e u₂) :
    exterior e (u₁-u₂) = exterior e u₁ - exterior e u₂ := by
  rw [eq_sub_iff_add_eq,← exterior_add (u₁ := u₁-u₂) H (ContDiff.sub a b) b,sub_add_cancel]

noncomputable def axis (H : Stratified e D i c) (α : V →L[ℝ] ℝ) :=
  α.comp H.first.toContinuousLinearMap

theorem smooth_axis (H : Stratified e D i c) (α : V →L[ℝ] ℝ) :
    smooth e (α ∘ H.horizontal.p) := by
  change ContDiff ℝ ∞ (fun x => α (H.horizontal.p (e.exp x)))
  simp only [H.horizontal_exp]
  exact (axis H α).contDiff

theorem gradient_axis (H : Stratified e D i c) (α : V →L[ℝ] ℝ) (x : G) :
    gradient e (α ∘ H.horizontal.p) x = axis H α := by
  have eq : (fun y => (α ∘ H.horizontal.p) (x * e.exp y)) =
      (fun y => α (H.horizontal.p x) + axis H α y) := by
    funext y
    rw [Function.comp_apply,H.horizontal.add,H.horizontal_exp,map_add]
    rfl
  rw [gradient,eq]
  exact ((axis H α).hasFDerivAt.const_add _).fderiv

end SymbolTest

end QINilpotent.PaperII
