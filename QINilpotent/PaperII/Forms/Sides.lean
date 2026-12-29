module

public import QINilpotent.PaperII.Forms.Contraction

/-! The two sides of the Stokes identity. The source law uses a
constant target test. For the target law only the inverse image of
the test support has to be compact. -/
@[expose] public section
namespace QINilpotent.PaperII.Forms
open Module Filter Topology Weak
open scoped ContDiff
open MeasureTheory Measure Set
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    {n : ℕ}
    [FiniteDimensional ℝ L]

noncomputable def b (C : Chain L (n+1)) (α : Form L n) : V :=
  H.first (contract C α)

theorem b_eq (C : Chain L (n+1)) (α : Form L n) (ξ : L →L[ℝ] ℝ) :
    ξ (i (b H C α)) = C (wedge (ξ.comp (H.layer 0).toContinuousLinearMap) α) := by
  rw [b,H.incl_first]
  exact contract_eq C α (ξ.comp (H.layer 0).toContinuousLinearMap)

omit [IsTopologicalGroup G] in
theorem plateau (e : ExpChart G L) {s : Set G} (hs : IsCompact s) :
    ∃ χ : Kernel e, ∀ x ∈ s, χ.val =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨r,hr⟩ := (hs.image e.exp.symm.continuous).isBounded.subset_ball 0
  let R := max r 1
  let f : ContDiffBump (0 : L) := ⟨R,R+1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    lt_add_one _⟩
  have sm : smooth e (f ∘ e.exp.symm) := by
    simpa only [smooth,Function.comp_def,e.exp.symm_apply_apply] using! f.contDiff
  refine ⟨⟨_,sm,f.hasCompactSupport.comp_homeomorph _,subset_univ _⟩,fun x hx => ?_⟩
  filter_upwards [e.exp.symm.continuous.continuousAt
    (isOpen_ball.mem_nhds (hr (mem_image_of_mem _ hx)))] with y hy
  exact f.one_of_mem_closedBall (mem_closedBall.mpr
    ((mem_ball.mp hy).le.trans (le_max_left _ _)))

omit [FiniteDimensional ℝ L] in
theorem gradient_plateau (e : ExpChart G L) {χ : G → ℝ} {a : ℝ} {x : G}
    (h : χ =ᶠ[𝓝 x] fun _ => a) : gradient e χ x = 0 := by
  have t : Tendsto (fun z => x * e.exp z) (𝓝 0) (𝓝 x) := by
    simpa only [e.zero,mul_one] using
      (show Continuous (fun z => x * e.exp z) from continuous_const.mul e.exp.continuous).tendsto 0
  have eq : (fun z => χ (x * e.exp z)) =ᶠ[𝓝 0] fun _ => a := h.comp_tendsto t
  rw [gradient,eq.fderiv_eq,fderiv_const_apply]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem pull_zero (A : L →L[ℝ] L) :
    (0 : Form L n).compContinuousLinearMap A = 0 := rfl

variable [MeasurableSpace G] (μ : Measure G)

def divFree (e : ExpChart G L) (i : V →ₗ[ℝ] L) (W : G → V) : Prop :=
  ∀ χ : Kernel e, (∫ x, gradient e χ.val x (i (W x)) ∂μ) = 0

variable [BorelSpace G] [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V] {q : ℕ} {α : Form L n} {C : Chain L (n+1)} {F : G → G}

theorem source (hC : Cycle e C) (hα : Closed e α)
    (wC : chainWeight e D (q+1) C) (wα : formWeight e D q α)
    (hf : LocallyLipschitz F) :
    divFree μ e i (fun x => b H C (α.compContinuousLinearMap (pansu e D F x))) := by
  intro χ
  have h := divergence H μ hC hα wC wα hf (test_smooth χ) (test_compact χ)
    (show smooth e (fun _ => 1) from contDiff_const)
  have z (x : G) : gradient e (fun _ => (1 : ℝ)) x = 0 := gradient_plateau e .rfl
  simpa only [gradedValue,piece,coefficient,boundary,b_eq,z,ContinuousLinearMap.zero_comp,
    wedge_zero,pull_zero,map_zero,mul_zero,
    add_zero,one_mul] using h

theorem target (hC : Cycle e C) (hα : Closed e α)
    (wC : chainWeight e D (q+1) C) (wα : formWeight e D q α)
    (hf : LocallyLipschitz F) (η : Kernel e) (hp : IsCompact (F ⁻¹' tsupport η.val)) :
    (∫ x, gradient e η.val (F x) (i (b H (push (pansu e D F x) C) α)) ∂μ) = 0 := by
  obtain ⟨χ,hχ⟩ := plateau e hp
  refine Eq.trans ?_ (divergence H μ hC hα wC wα hf (test_smooth χ) (test_compact χ)
    (test_smooth η))
  apply integral_congr_ae
  filter_upwards with x
  simp only [gradedValue,piece,coefficient,boundary,b_eq,push_apply]
  by_cases hx : F x ∈ tsupport η.val
  · rw [(hχ x hx).eq_of_nhds,gradient_plateau e (hχ x hx),ContinuousLinearMap.zero_comp,
      wedge_zero,map_zero,mul_zero,zero_add,one_mul]
  · have z := image_eq_zero_of_notMem_tsupport
      (show F x ∉ tsupport (gradient e η.val) from fun h => hx (gradient_support e η.val h))
    simp [image_eq_zero_of_notMem_tsupport hx,z,wedge_zero,pull_zero]

end QINilpotent.PaperII.Forms
