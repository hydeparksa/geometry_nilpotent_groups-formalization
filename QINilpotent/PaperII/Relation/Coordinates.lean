module

public import QINilpotent.PaperII.Relation.Stokes

/-! Expand the horizontal derivative and its antisymmetric
second derivative in a basis. The latter is the bracket term. -/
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

noncomputable def coord (j : ι) := (u.coord j).toContinuousLinearMap

omit [FiniteDimensional ℝ L] in
theorem expand (ξ : V →L[ℝ] ℝ) (v : V) :
    ∑ j, ξ (u j) * coord u j v = ξ v := by
  conv_rhs => rw [← u.sum_repr v,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl

omit [FiniteDimensional ℝ L] in
theorem area_expand (ξ η : V →L[ℝ] ℝ) (R : V →L[ℝ] V) :
    ∑ j, η (u j) • area ξ ((coord u j).comp R) = area ξ (η.comp R) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [sum_apply,area_apply]
  simp only [smul_apply,area_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,mul_sub,
    mul_left_comm (η _) (ξ _),Finset.sum_sub_distrib,← Finset.mul_sum,expand]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem hessian (H : Stratified e D i c) (hb : smooth e b) (y : G) (v w : L) :
    field e v (gradient e b) y w = field e v (field e w b) y := by
  have t := (field_zero H.smooth (hb.gradient H.smooth) y v).clm_apply
    (hasDerivAt_const (0 : ℝ) w)
  have he := t.unique (field_zero H.smooth (hb.field H.smooth w) y v)
  simpa only [map_zero,add_zero] using he

omit [FiniteDimensional ℝ L] in
theorem second (H : Stratified e D i c) (hb : smooth e b) (y : G) (v w : V) :
    ∑ j, diff i e (field e (i (u j)) b) y v * coord u j w =
      field e (i v) (field e (i w) b) y := by
  rw [← hessian H hb]
  let ξ := (field e (i v) (gradient e b) y).comp i.toContinuousLinearMap
  refine Eq.trans ?_ (expand u ξ w)
  exact Finset.sum_congr rfl fun j _ => congrArg (· * coord u j w) (hessian H hb y (i v) (i (u j))).symm

theorem curl (H : Stratified e D i c) (hb : smooth e b) (y : G) (v w : V) :
    ∑ j, (diff i e (field e (i (u j)) b) y v * coord u j w -
      diff i e (field e (i (u j)) b) y w * coord u j v) =
      gradient e b y (e.ad (i v) (i w)) := by
  have br : Weak.bracket H.triangular (i v) (i w) = e.ad (i v) (i w) :=
    (ExpChart.ad_deriv_apply H.smooth _ _).deriv
  rw [Finset.sum_sub_distrib,second u H hb,second u H hb,
    field_commutator H.triangular H.smooth hb,br]
  rfl

end QINilpotent.PaperII.Relation
