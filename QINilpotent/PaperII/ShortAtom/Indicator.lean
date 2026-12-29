module

public import QINilpotent.PaperII.ShortDirectional.Constants
public import QINilpotent.PaperII.ShortAtoms.Formula

/-! On two finite fibres, equality of all scalar power sums implies equality of the signed masses on every level, including the zero level. -/
@[expose] public section
namespace QINilpotent.PaperII.ShortDirectional
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Complex Area Crossing Short Stratified
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {D : Dilations G} {F : G → G}
    {s : Set G} {b : G → ℝ} {y z : G} {f g : G → ℂ}

theorem atom_exists (b : G → ℝ) (t : (preimages F s y).Finite)
    (n : fibreSum e D F s (fun _ => 1) y ≠ 0) :
    ∃ r : ℝ, fibreSum e D F s ((b ⁻¹' {r}).indicator (fun _ => 1)) y ≠ 0 := by
  classical
  by_contra! h
  apply n
  let I := preimages F s y
  let : Fintype I := t.fintype
  let v (x : I) := b x.val
  let S := Finset.univ.image v
  have m (x : I) (_ : x ∈ Finset.univ) : v x ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simp only [fibreSum,Area.total,tsum_fintype]
  rw [← Finset.sum_fiberwise_of_maps_to m]
  refine Finset.sum_eq_zero fun j _ => ?_
  have t := h j
  simp only [fibreSum,Area.total,tsum_fintype] at t
  rw [Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) t
  by_cases a : b x.val = j
  · rw [ite_eq_left a,indicator_of_mem a]
  rw [ite_eq_right a,indicator_of_notMem a,smul_zero]

theorem sum_agree (p : EqOn f g (preimages F s z)) :
    fibreSum e D F s f z = fibreSum e D F s g z :=
  tsum_congr fun x => congrArg (fun r : ℂ => sign (signed e D F x.val) • r) (p x.property)

theorem scalar_interpolation (u : (preimages F s y).Finite)
    (v : (preimages F s z).Finite)
    (h : ∀ n : ℕ, fibreSum e D F s (fun x => (b x : ℂ)^n) y =
      fibreSum e D F s (fun x => (b x : ℂ)^n) z) (r : ℝ) :
    fibreSum e D F s ((b ⁻¹' {r}).indicator (fun _ => 1)) y =
    fibreSum e D F s ((b ⁻¹' {r}).indicator (fun _ => 1)) z := by
  let a (_ : Unit) (x : G) : ℂ := b x
  let f := (b ⁻¹' {r}).indicator (fun _ => (1:ℂ))
  obtain ⟨g,k,q⟩ := interpolate (a := a) (p := fun _ => True) (f := f) (u.union v)
    (fun x _ y _ m => by
      have t : b x = b y := ofReal_injective (m () trivial)
      simp [f,Set.indicator,t])
  have d (n : ℕ) :
      fibreSum e D F s (fun x => g x * (b x : ℂ)^n) y =
      fibreSum e D F s (fun x => g x * (b x : ℂ)^n) z := by
    let : Fintype (preimages F s y) := u.fintype
    let : Fintype (preimages F s z) := v.fintype
    clear q
    induction k generalizing n with
    | one => simpa only [one_mul] using h n
    | add _ _ p t =>
      simp only [fibreSum,Area.total,tsum_fintype,add_mul,smul_add,Finset.sum_add_distrib] at *
      rw [p n,t n]
    | scale c _ t =>
      simp only [fibreSum,Area.total,tsum_fintype,mul_assoc,← mul_smul_comm,← Finset.mul_sum] at *
      rw [t n]
    | letter _ _ t =>
      simpa only [a,pow_succ',mul_left_comm,mul_assoc] using t (n+1)
  have w := d 0
  simp only [pow_zero,mul_one] at w
  exact (sum_agree (q.mono subset_union_left)).symm.trans (w.trans
    (sum_agree (q.mono subset_union_right)))

end QINilpotent.PaperII.ShortDirectional
