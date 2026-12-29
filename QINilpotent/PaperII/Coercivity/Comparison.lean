module

public import QINilpotent.PaperII.Detection.Centraliser

/-! A family of linear maps in finite dimensions controls any map
vanishing on their common kernel. Only finitely many are needed. -/
@[expose] public section
namespace QINilpotent.PaperII.Coercivity
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Homology Detection Cartan
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ E] {ι : Type*}

theorem finite_intersection (f : ι → Submodule ℝ E) :
    ∃ t : Finset ι, ∀ x : E, (∀ i ∈ t, x ∈ f i) → ∀ i, x ∈ f i := by
  classical
  let s (t : Finset ι) := ⨅ i ∈ t, f i
  obtain ⟨U,⟨t,rfl⟩,m⟩ := exists_minimal_of_wellFoundedLT (fun U => U ∈ range s)
    ⟨s ∅,∅,rfl⟩
  refine ⟨t,fun x h i => ?_⟩
  have b : s (insert i t) ≤ s t :=
    le_iInf fun j => le_iInf fun a => iInf₂_le j (Finset.mem_insert_of_mem a)
  have a : x ∈ s t := by simpa only [s,Submodule.mem_iInf] using h
  have l : s t ≤ s (insert i t) := m ⟨_,rfl⟩ b
  have k : s (insert i t) ≤ f i := iInf₂_le i (Finset.mem_insert_self i t)
  exact k (l a)

theorem compare (f : E →ₗ[ℝ] F) (g : E →ₗ[ℝ] W)
    (h : ∀ x, f x = 0 → g x = 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖g x‖^2 ≤ C * ‖f x‖^2 := by
  obtain ⟨r,hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩))
  let T := (g.comp r).toContinuousLinearMap
  refine ⟨‖T‖^2,sq_nonneg _,fun x => ?_⟩
  have b : f (r (f.rangeRestrict x)) = f x :=
    congrArg Subtype.val (LinearMap.congr_fun hr (f.rangeRestrict x))
  have a := h (r (f.rangeRestrict x) - x) (by rw [map_sub,b,sub_self])
  rw [map_sub,sub_eq_zero] at a
  have d : ‖g x‖ ≤ ‖T‖ * ‖f x‖ := by
    conv_lhs => rw [← a]
    exact T.le_opNorm (f.rangeRestrict x)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) d 2

theorem compare_family (f : ι → E →ₗ[ℝ] F) (g : E →ₗ[ℝ] W)
    (h : ∀ x, (∀ i, f i x = 0) → g x = 0) :
    ∃ (s : Finset ι) (C : ℝ), 0 ≤ C ∧ ∀ x, ‖g x‖^2 ≤ C * ∑ i ∈ s, ‖f i x‖^2 := by
  classical
  obtain ⟨s,t⟩ := finite_intersection (fun i => (f i).ker)
  let L : E →ₗ[ℝ] (s → F) := LinearMap.pi fun i => f i.val
  have k (x) (d : L x = 0) : g x = 0 :=
    h x (t x fun i m => congrFun d ⟨i,m⟩)
  obtain ⟨C,c,d⟩ := compare L g k
  refine ⟨s,C,c,fun x => (d x).trans (mul_le_mul_of_nonneg_left ?_ c)⟩
  let r := ∑ i ∈ s, ‖f i x‖^2
  have u : 0 ≤ r := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have b : ‖L x‖ ≤ √r := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖f i x‖^2)
      (fun _ _ => sq_nonneg _) i.property)
  exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans_eq (Real.sq_sqrt u)

end QINilpotent.PaperII.Coercivity
