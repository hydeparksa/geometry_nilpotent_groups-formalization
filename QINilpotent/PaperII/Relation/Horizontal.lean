module

public import QINilpotent.PaperII.Relation.Area

/-! A horizontal relation is a two-cycle in the full Lie
algebra. Each of its real components has weight two. Horizontal
covectors give closed forms of weight one. -/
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

noncomputable def hor (H : Stratified e D i c) (ξ : V →L[ℝ] ℝ) :=
  ξ.comp H.first.toContinuousLinearMap

noncomputable def diff (i : V →ₗ[ℝ] L) (e : ExpChart G L) (b : G → ℝ) (x : G) :=
  (gradient e b x).comp i.toContinuousLinearMap

noncomputable def lift (i : V →ₗ[ℝ] L) (C : Form V 2 →L[ℝ] ℂ) : Form L 2 →L[ℝ] ℂ :=
  C.comp (ContinuousAlternatingMap.compContinuousLinearMapCLM i.toContinuousLinearMap)

def IsRelation (e : ExpChart G L) (i : V →ₗ[ℝ] L) (C : Form V 2 →L[ℝ] ℂ) :=
  ∀ α : Form L 1, lift i C (ce e α) = 0

omit [FiniteDimensional ℝ V] in
theorem ce_cov (H : Stratified e D i c) (ξ : L →L[ℝ] ℝ) (v : Fin 2 → L) :
    ce e (cov ξ) v = -ξ (e.ad (v 0) (v 1)) := by
  rw [ce_apply H,terms,Fin.sum_univ_one,show Finset.Ici (0 : Fin 1) = Finset.univ by decide,Fin.sum_univ_one]
  change -((-1 : ℤ)^(0+0) • ξ (e.ad (v 0) (v 1))) = _
  simp

omit [FiniteDimensional ℝ V] in
theorem hor_closed (H : Stratified e D i c) (ξ : V →L[ℝ] ℝ) :
    Closed e (cov (hor H ξ)) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ce_cov H]
  change -ξ (H.first _) = 0
  rw [H.first_ad,map_zero,neg_zero]

omit [FiniteDimensional ℝ V] in
theorem hor_weight (H : Stratified e D i c) (ξ : V →L[ℝ] ℝ) :
    formWeight e D 1 (cov (hor H ξ)) := by
  intro r hr
  apply ContinuousAlternatingMap.ext
  intro v
  change ξ (H.first (D.linear e r (v 0))) = r^1 • ξ (H.first (v 0))
  rw [H.first_scale hr,map_smul,pow_one]

omit [FiniteDimensional ℝ L] in
theorem lift_weight (H : Stratified e D i c) (C : Form V 2 →L[ℝ] ℂ) (p : ℂ →L[ℝ] ℝ) :
    chainWeight e D 2 (p.comp (lift i C)) := by
  intro r hr β
  have eq : (β.compContinuousLinearMap (D.linear e r)).compContinuousLinearMap
      i.toContinuousLinearMap = r^2 • β.compContinuousLinearMap i.toContinuousLinearMap := by
    apply ContinuousAlternatingMap.ext
    intro v
    change β (D.linear e r ∘ i ∘ v) = r^2 • β (i ∘ v)
    have t : D.linear e r ∘ i ∘ v = fun j => r • (i ∘ v) j := funext fun _ => H.linear_first hr _
    rw [t]
    simpa using β.map_smul_univ (fun _ => r) (i ∘ v)
  simp only [ContinuousLinearMap.comp_apply,lift,ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
    eq,map_smul]

end QINilpotent.PaperII.Relation
