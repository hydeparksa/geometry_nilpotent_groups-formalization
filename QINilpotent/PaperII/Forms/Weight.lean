module

public import QINilpotent.PaperII.Forms.Boundary
public import QINilpotent.PaperII.Mean.Pullback

/-! The two boundary terms have the same weight. Taking the derivative
in stratum j contributes j + 1 to the output weight, so only stratum
zero can survive in the limit. -/
@[expose] public section
namespace QINilpotent.PaperII.Forms
open Module Filter Topology Weak
open scoped ContDiff
open MeasureTheory Measure Set

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    {n : ℕ}
    [FiniteDimensional ℝ L]
    {α : Form L n} {C : Chain L (n+1)} {F : G → G} {χ η : G → ℝ}
    {q : ℕ}

def formWeight (e : ExpChart G L) (D : Dilations G) (q : ℕ) (α : Form L n) : Prop :=
  ∀ r : ℝ, 0 < r → α.compContinuousLinearMap (D.linear e r) = r^q • α

def chainWeight (e : ExpChart G L) (D : Dilations G) (q : ℕ) (C : Chain L n) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ β, C (β.compContinuousLinearMap (D.linear e r)) = r^q • C β

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem formWeight.scale (h : formWeight e D q α) {r : ℝ} (hr : 0 < r)
    {A T : L →L[ℝ] L} (ht : ∀ v, D.linear e r (T v) = A (D.linear e r v)) :
    (α.compContinuousLinearMap A).compContinuousLinearMap (D.linear e r) =
      r^q • α.compContinuousLinearMap T := by
  apply ContinuousAlternatingMap.ext
  intro v
  have eq := congrArg (simple (T ∘ v)) (h r hr)
  simp only [simple_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def,smul_apply,ht] at eq ⊢
  exact eq

include H in
theorem coefficient_cont (C : Chain L (n+1)) (α : Form L n) (hχ : smooth e χ) (hη : smooth e η)
    (T : L →L[ℝ] L) : Continuous (coefficient e C α χ η T) := by
  let a := fun x => (gradient e χ x).comp T
  let b := fun y => (gradient e η y).comp T
  have ca : Continuous a := (hχ.gradient H.smooth).continuous.clm_comp continuous_const
  have cb : Continuous b := (hη.gradient H.smooth).continuous.clm_comp continuous_const
  have p : Continuous (fun A : L →L[ℝ] L => α.compContinuousLinearMap A) :=
    (smooth_pull (contDiff_const (c := α)) contDiff_id).continuous
  have eq : coefficient e C α χ η T = fun z =>
      C (wedge ((η z.2.1) • a z.1 + (χ z.1) • (b z.2.1).comp z.2.2)
        (α.compContinuousLinearMap z.2.2)) := funext fun _ => coefficient_eq _ _ _ _ _ _ _ _ _
  rw [eq]
  exact C.continuous.comp (wedge_cont.comp
    ((((hη.continuous.comp continuous_snd.fst).smul (ca.comp continuous_fst)).add
      ((hχ.continuous.comp continuous_fst).smul
        ((cb.comp continuous_snd.fst).clm_comp continuous_snd.snd))).prodMk
          (p.comp continuous_snd.snd)))

theorem coefficient_weight (hC : chainWeight e D (q+1) C) (hα : formWeight e D q α)
    (χ η : G → ℝ) (j : ℕ) :
    pullbackWeight e D (q+1) (q+1+j)
      (coefficient e C α χ η (H.layer j).toContinuousLinearMap) := by
  intro r hr A T ht x y
  let d := D.linear e r
  let M := (H.layer j).toContinuousLinearMap
  let ξ (B : L →L[ℝ] L) := η y • ((gradient e χ x).comp M) +
    χ x • (((gradient e η y).comp M).comp B)
  have he (v : L) : M (d v) = r^(j+1) • M v := H.layer_scale j hr v
  have eq : (ξ A).comp d = r^(j+1) • ξ T := by
    ext v
    have hh : A (d v) = d (T v) := (ht v).symm
    simp only [ξ,ContinuousLinearMap.comp_apply,add_apply,smul_apply,hh,he,map_smul,
      smul_eq_mul]
    ring
  rw [coefficient_eq,coefficient_eq]
  change r^(q+1) • C (wedge (ξ A) _) = r^(q+1+j) • C (wedge (ξ T) _)
  rw [← hC r hr,wedge_pull,eq,hα.scale hr ht,wedge_smul,wedge_smul_right,
    map_smul,map_smul,smul_smul,← pow_add,show j+1+q = q+1+j by omega]

end QINilpotent.PaperII.Forms
