module

public import QINilpotent.PaperII.Weak.Differential
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Regular functionals on the test space. Real tests separate
continuous real functions on the interior of the domain. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology
open scoped ContDiff

variable {G L : Type*} [TopologicalSpace G] [Group G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [MeasurableSpace G] [BorelSpace G] {e : ExpChart G L} {Ω : Set G}
    (ρ : Measure G) [IsFiniteMeasureOnCompacts ρ]

theorem test_integrable (φ : Test e Ω) {f : G → ℝ} (hf : Continuous f) :
    Integrable (fun y => φ.val y * f y) ρ :=
  ((test_cont φ).mul hf).integrable_of_hasCompactSupport
    ((test_compact φ).mul_right (f' := f))

noncomputable def regular (e : ExpChart G L) (Ω : Set G) :
    C(G, ℝ) →ₗ[ℝ] Functional e Ω where
  toFun f := {
    toFun φ := ((∫ y, φ.val y * f y ∂ρ : ℝ) : ℂ)
    map_add' := by
      intro φ ψ
      simp only [Submodule.coe_add,Pi.add_apply,add_mul,
        integral_add (test_integrable ρ φ f.continuous) (test_integrable ρ ψ f.continuous),
        Complex.ofReal_add]
    map_smul' := by
      intro c φ
      simp [mul_assoc,integral_const_mul,Complex.real_smul] }
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro φ
    simp only [add_apply,mul_add,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,
      integral_add (test_integrable ρ φ f.continuous) (test_integrable ρ φ g.continuous),
      Complex.ofReal_add]
  map_smul' := by
    intro c f
    apply LinearMap.ext
    intro φ
    simp [mul_left_comm _ c,integral_const_mul,Complex.real_smul]

theorem regular_apply (f : C(G, ℝ)) (φ : Test e Ω) :
    regular ρ e Ω f φ = ((∫ y, φ.val y * f y ∂ρ : ℝ) : ℂ) := rfl

variable [FiniteDimensional ℝ L] [IsOpenPosMeasure ρ]

omit [MeasurableSpace G] [BorelSpace G] in
theorem test_bump {x : G} {U : Set G} (h : U ∈ 𝓝 x) (hU : U ⊆ Ω) :
    ∃ φ : Test e Ω, tsupport φ.val ⊆ U ∧ 0 ≤ φ.val ∧ φ.val x = 1 := by
  have nh : e.exp ⁻¹' U ∈ 𝓝 (e.exp.symm x) :=
    e.exp.continuous.continuousAt.preimage_mem_nhds (by simpa using h)
  obtain ⟨f,sub,comp,sm,rng,hx⟩ := exists_contDiff_tsupport_subset (n := ⊤) nh
  have ss : tsupport (f ∘ e.exp.symm) ⊆ U := by
    intro y hy
    have mem : e.exp.symm y ∈ tsupport f := tsupport_comp_subset_preimage
      f e.exp.symm.continuous hy
    simpa using sub mem
  have s : smooth e (f ∘ e.exp.symm) := by simpa [smooth,Function.comp_def] using sm
  exact ⟨⟨_,s,comp.comp_homeomorph e.exp.symm,ss.trans hU⟩,ss,
    fun y => (rng (Set.mem_range_self (e.exp.symm y))).1,hx⟩

theorem regular_ne_zero {f : C(G, ℝ)} {x : G} (hx : Ω ∈ 𝓝 x) (hf : 0 < f x) :
    regular ρ e Ω f ≠ 0 := by
  have hu : Ω ∩ {y | 0 < f y} ∈ 𝓝 x :=
    inter_mem hx (f.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hf))
  obtain ⟨φ,sub,nn,val⟩ := test_bump (e := e) hu Set.inter_subset_left
  have nonneg : 0 ≤ fun y => φ.val y * f y := by
    intro y
    change 0 ≤ φ.val y * f y
    by_cases h : φ.val y = 0
    · simp [h]
    exact mul_nonneg (nn y) (le_of_lt (sub (subset_tsupport _ h)).2)
  have pos : 0 < ∫ y, φ.val y * f y ∂ρ :=
    ((test_cont φ).mul f.continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (x := x) ((test_compact φ).mul_right (f' := f)) nonneg (by simpa [val] using hf.ne')
  intro hz
  have eq := LinearMap.congr_fun hz φ
  rw [regular_apply,LinearMap.zero_apply,Complex.ofReal_eq_zero] at eq
  exact pos.ne' eq

theorem regular_eqOn {f g : C(G, ℝ)} (h : regular ρ e Ω f = regular ρ e Ω g) :
    Set.EqOn f g (interior Ω) := by
  intro x hx
  have nh := mem_interior_iff_mem_nhds.mp hx
  rcases lt_trichotomy (f x) (g x) with lt | eq | gt
  · exact (regular_ne_zero ρ (e := e) (f := g - f) nh (sub_pos.mpr lt)
      (by rw [map_sub,h,sub_self])).elim
  · exact eq
  · exact (regular_ne_zero ρ (e := e) (f := f - g) nh (sub_pos.mpr gt)
      (by rw [map_sub,h,sub_self])).elim

theorem regular_injective : Function.Injective (regular ρ e Set.univ) := by
  intro f g h
  exact ContinuousMap.ext fun x => regular_eqOn ρ h (by simp)

end QINilpotent.PaperII.Weak
