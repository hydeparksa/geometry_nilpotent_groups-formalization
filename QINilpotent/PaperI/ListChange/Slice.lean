module

public import QINilpotent.PaperI.ListTransfer.Weight
public import QINilpotent.PaperI.EstimateTests.Derivative
public import QINilpotent.PaperII.Weak.Integration

/-! Changing lists, Paper I §3. Pull a test back along the homomorphism
and multiply by a cutoff in the small group. No immersion is needed. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported ContDiff

open Estimates

variable {G H L M : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M} {p : H →* G} (hp : Continuous p)
    (law : smoothLaw e) (law' : smoothLaw d)
    {φ : Kernel d} {ψ : Kernel e} {K : Set L} {y : G}

theorem field_mass [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] [IsMulRightInvariant ν]
    (v : L) (ψ : Kernel e) : ∫ g, (testField law univ v ψ).val g ∂ν = 0 := by
  have q := regular_derivative ν law v (f := ⟨fun _ => 1,continuous_const⟩)
    (g := ⟨fun _ => 0,continuous_const⟩) (fun _ _ => hasDerivAt_const _ _)
  have t := DFunLike.congr_fun q ψ
  simpa only [weakField_apply,regular_apply,ContinuousMap.coe_mk,mul_one,mul_zero,
    integral_zero,Complex.ofReal_zero,neg_eq_zero,Complex.ofReal_eq_zero] using t

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
include hp law in
theorem slice_smooth (φ : Kernel d) (ψ : Kernel e) (y : G) :
    smooth d (fun h => φ.val h * ψ.val (y*p h)) := by
  have c := (value_smooth φ).mul ((law.translate (test_smooth ψ) y).comp
    (d.logHom e p hp).contDiff)
  simpa only [smooth,Function.comp_def,value,ExpChart.exp_logHom] using c

noncomputable def slice (φ : Kernel d) (ψ : Kernel e) (y : G) : Kernel d :=
  ⟨fun h => φ.val h * ψ.val (y*p h),slice_smooth hp law φ ψ y,
    (test_compact φ).mul_right,subset_univ _⟩

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem slice_val (φ : Kernel d) (ψ : Kernel e) (y : G) (h : H) :
    (slice hp law φ ψ y).val h = φ.val h * ψ.val (y*p h) := rfl

theorem slice_field (φ : Kernel d) (ψ : Kernel e) (y : G) (v : M) :
    testField law' univ v (slice hp law φ ψ y) =
      slice hp law (testField law' univ v φ) ψ y +
      slice hp law φ (testField law univ (d.logHom e p hp v) ψ) y := by
  apply Subtype.ext
  funext h
  have t := (field_zero law' (test_smooth φ) h v).mul
    (field_zero law (test_smooth ψ) (y*p h) (d.logHom e p hp v))
  simp only [zero_smul,d.zero,e.zero,mul_one,mul_assoc] at t
  have a := field_zero law' (test_smooth (slice hp law φ ψ y)) h v
  have line (t : ℝ) : p (d.exp (t • v)) = e.exp (t • d.logHom e p hp v) := by
    rw [← map_smul,ExpChart.exp_logHom]
  simp only [slice_val,map_mul,line] at a
  exact a.unique t

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem slice_supported (φ : Kernel d) (ψ : Kernel e) (y : G) :
    Supported (tsupport (value φ)) (slice hp law φ ψ y) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  exact subset_tsupport _ (fun h => hx (by
    simp only [value,slice_val,show φ.val (d.exp x) = 0 from h,zero_mul]))

def bases (p : H →* G) (φ : Kernel d) (E : Set G) := E * (p '' tsupport φ.val)⁻¹

omit [IsTopologicalGroup H] in
include hp in
theorem bases_compact (φ : Kernel d) (hK : IsCompact K) :
    IsCompact (bases p φ (e.exp '' K)) :=
  (hK.image e.exp.continuous).mul (((test_compact φ).image hp).inv)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem slice_outside (hs : Supported K ψ) (hy : y ∉ bases p φ (e.exp '' K)) :
    slice hp law φ ψ y = 0 := by
  apply Subtype.ext
  funext h
  change φ.val h * ψ.val (y*p h) = 0
  by_contra ht
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp ht
  have k : e.exp.symm (y*p h) ∈ tsupport (value ψ) :=
    subset_tsupport _ (by simpa only [Function.mem_support,value,e.exp.apply_symm_apply] using b)
  exact hy ⟨y*p h,⟨_,hs k,e.exp.apply_symm_apply _⟩,(p h)⁻¹,
    inv_mem_inv.mpr (mem_image_of_mem _ (subset_tsupport _ a)),mul_inv_cancel_right _ _⟩

end QINilpotent.PaperI.Transfer
