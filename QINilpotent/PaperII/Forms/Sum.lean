module

public import QINilpotent.PaperII.Forms.Weight

/-! Resolve the two test derivatives into their homogeneous components.
The sum includes index zero even when the step bound is zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Forms
open Module Filter Topology Weak
open scoped ContDiff
open MeasureTheory Set

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    {n : ℕ}
    [FiniteDimensional ℝ L]
    {α : Form L n} {C : Chain L (n+1)} {F : G → G} {χ η : G → ℝ}

noncomputable def piece (C : Chain L (n+1)) (α : Form L n) (χ η : G → ℝ) (j : ℕ) :=
  coefficient e C α χ η (H.layer j).toContinuousLinearMap

omit [FiniteDimensional ℝ L] in
theorem coefficient_off (e : ExpChart G L) (C : Chain L (n+1)) (α : Form L n)
    (χ η : G → ℝ) (T A : L →L[ℝ] L) {x : G} (hx : x ∉ tsupport χ) (y : G) :
    coefficient e C α χ η T (x,y,A) = 0 := by
  have hv := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (gradient e χ) from fun h => hx (gradient_support e χ h))
  rw [coefficient_eq,image_eq_zero_of_notMem_tsupport hx,hv,zero_smul,add_zero]
  have z : ((η y) • ((0 : L →L[ℝ] ℝ).comp T)).smulRight (α.compContinuousLinearMap A) = 0 := by
    ext v
    simp
  rw [wedge,z,alt_zero,map_zero]

omit [FiniteDimensional ℝ L] in
theorem layer_sum (x : L) : ∑ j ∈ Finset.range (c+1), H.layer j x = x := by
  have h := H.layer_mem c x
  rw [H.stop,Submodule.mem_bot] at h
  rw [Finset.sum_range_succ,H.sum_layers,h,add_zero]

theorem coefficient_sum (C : Chain L (n+1)) (α : Form L n) (χ η : G → ℝ)
    (x y : G) (A : L →L[ℝ] L) :
    ∑ j ∈ Finset.range (c+1), piece H C α χ η j (x,y,A) =
      coefficient e C α χ η (ContinuousLinearMap.id ℝ L) (x,y,A) := by
  let T (j : ℕ) := (H.layer j).toContinuousLinearMap
  let ξ (M : L →L[ℝ] L) := η y • ((gradient e χ x).comp M) +
    χ x • (((gradient e η y).comp M).comp A)
  let β := α.compContinuousLinearMap A
  simp only [piece,coefficient_eq,← map_sum]
  apply congrArg C
  have eq : ∑ j ∈ Finset.range (c+1), (ξ (T j)).smulRight β =
      (ξ (ContinuousLinearMap.id ℝ L)).smulRight β := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [sum_apply,ContinuousLinearMap.smulRight_apply,← Finset.sum_smul]
    apply congrArg (fun r : ℝ => r • β)
    simp only [ξ,add_apply,smul_apply,ContinuousLinearMap.comp_apply,Finset.sum_add_distrib,
      ← Finset.smul_sum,← map_sum]
    change η y • gradient e χ x (∑ j ∈ Finset.range (c+1), H.layer j v) +
      χ x • gradient e η y (∑ j ∈ Finset.range (c+1), H.layer j (A v)) = _
    rw [layer_sum H,layer_sum H]
    rfl
  exact (map_sum (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ L ℝ)
    (fun j => (ξ (T j)).smulRight β) (Finset.range (c+1))).symm.trans
      (congrArg alt eq)

end QINilpotent.PaperII.Forms
