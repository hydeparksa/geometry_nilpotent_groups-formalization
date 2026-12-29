module

public import QINilpotent.PaperII.Relation.Coordinates

/-! At a point of differentiability the second derivatives
sum to the Chevalley–Eilenberg differential evaluated on the original
cycle. Only the image of horizontal brackets is needed. -/
@[expose] public section
namespace QINilpotent.PaperII.Relation
open Module Filter Topology Set Metric Weak Forms MeasureTheory NNReal
open MeasureTheory.Measure (IsHaarMeasure)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {ξ η ζ : V →L[ℝ] ℝ} {C : Form V 2 →L[ℝ] ℂ}
    {A : V →ₗ[ℝ] V} {J K : V →L[ℝ] V} {a : G → ℂ}
    {P : L →L[ℝ] L} {b χ : G → ℝ} {x y : G}
    {ι : Type*} [Fintype ι] (u : Basis ι ℝ V)

def Compatible (H : Stratified e D i c) (P : L →L[ℝ] L) :=
  ∀ v w, P (e.ad (i v) (i w)) = e.ad (i (block H P v)) (i (block H P w))

theorem compatible [IsIsometricSMul G G] {F : G → G} (hf : LocallyLipschitz F)
    (h : blockAt H.horizontal F x A) :
    (block H (pansu e D F x)).toLinearMap = A ∧ Compatible H (pansu e D F x) := by
  obtain ⟨U,lim,_,r⟩ := h
  have hc := lim.continuous hf
  rw [lim.pansu_eq hc]
  let P := e.logHom e U hc
  have hor (v : V) : P (i v) = i (A v) :=
    e.exp.injective ((e.exp_logHom _ _ _ _).trans (r v))
  have eq (v : V) : block H P v = A v := by
    change H.first (P (i v)) = _
    rw [hor,H.first_incl]
  refine ⟨LinearMap.ext eq,?_⟩
  intro v w
  rw [ExpChart.logHom_ad H.smooth H.smooth,eq,eq,hor,hor]

theorem cancel (H : Stratified e D i c) (h : IsRelation e i C)
    (hb : smooth e b) (y : G) (t : Compatible H P) :
    ∑ j, C (area ((diff i e (field e (i (u j)) b) y).comp (block H P))
      ((coord u j).comp (block H P))) = 0 := by
  let β := cov ((gradient e b y).comp P)
  have eq : ∑ j, area ((diff i e (field e (i (u j)) b) y).comp (block H P))
      ((coord u j).comp (block H P)) =
        -(ce e β).compContinuousLinearMap i.toContinuousLinearMap := by
    apply ContinuousAlternatingMap.ext
    intro v
    unfold β
    rw [sum_apply,neg_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ce_cov H,neg_neg]
    simp only [area_apply,ContinuousLinearMap.comp_apply,Function.comp_apply]
    rw [curl u H hb,← t]; rfl
  rw [← map_sum,eq,map_neg,neg_eq_zero]
  exact h β

theorem sum_value (H : Stratified e D i c) (h : IsRelation e i C) (hb : smooth e b)
    (χ : G → ℝ) (x y : G) (t : Compatible H P) :
    ∑ j, value H C χ (field e (i (u j)) b) (coord u j) x y P =
      C (area (diff i e χ x) ((diff i e b y).comp (block H P))) := by
  simp only [value,Finset.sum_add_distrib,← Finset.smul_sum,cancel u H h hb y t,smul_zero,add_zero]
  rw [← area_expand u,map_sum]
  exact Finset.sum_congr rfl fun j _ => (map_smul C _ _).symm

end QINilpotent.PaperII.Relation
