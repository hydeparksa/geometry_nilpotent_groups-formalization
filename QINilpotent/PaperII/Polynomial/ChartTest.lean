module

public import QINilpotent.PaperII.Weak.Regular

/-! The same test space in exponential coordinates. In addition
to the left invariant fields we use ordinary constant derivatives.
Their formal transposes act on the whole algebraic dual. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {Ω : Set G}

def value (φ : Test e Ω) (x : L) : ℝ := φ.val (e.exp x)

theorem value_smooth (φ : Test e Ω) : ContDiff ℝ ∞ (value φ) := test_smooth φ

theorem value_compact (φ : Test e Ω) : HasCompactSupport (value φ) :=
  (test_compact φ).comp_homeomorph e.exp

theorem value_support (φ : Test e Ω) : tsupport (value φ) ⊆ e.exp ⁻¹' Ω :=
  (tsupport_comp_subset_preimage _ e.exp.continuous).trans (preimage_mono (test_support φ))

theorem value_ext {φ ψ : Test e Ω} (h : ∀ x, value φ x = value ψ x) : φ = ψ :=
  Subtype.ext (funext fun y => e.exp.surjective y |>.elim fun x hx => hx ▸ h x)

def ofChart (f : L → ℝ) (s : ContDiff ℝ ∞ f) (c : HasCompactSupport f)
    (u : tsupport f ⊆ e.exp ⁻¹' Ω) : Test e Ω :=
  ⟨f ∘ e.exp.symm,by simpa only [smooth,Function.comp_def,e.exp.symm_apply_apply] using s,
    c.comp_homeomorph e.exp.symm,fun y hy => by
      have m := u (tsupport_comp_subset_preimage f e.exp.symm.continuous hy)
      simpa only [mem_preimage,e.exp.apply_symm_apply] using m⟩

theorem value_ofChart {f : L → ℝ} (s : ContDiff ℝ ∞ f) (c : HasCompactSupport f)
    (u : tsupport f ⊆ e.exp ⁻¹' Ω) (x : L) : value (ofChart f s c u) x = f x := by
  simp [ofChart,value]

noncomputable def ordinary (v : L) : End ℝ (Test e Ω) where
  toFun φ := ofChart (fun x => fderiv ℝ (value φ) x v)
    (((value_smooth φ).fderiv_right (by simp)).clm_apply contDiff_const)
    ((value_compact φ).fderiv_apply ℝ v)
    ((tsupport_fderiv_apply_subset ℝ v).trans (value_support φ))
  map_add' := by
    intro φ ψ
    apply value_ext
    intro x
    change value _ x = value _ x + value _ x
    rw [value_ofChart,value_ofChart,value_ofChart]
    change fderiv ℝ (value φ + value ψ) x v = _
    rw [fderiv_add ((value_smooth φ).differentiable (by simp) _)
      ((value_smooth ψ).differentiable (by simp) _)]
    rfl
  map_smul' := by
    intro r φ
    apply value_ext
    intro x
    change value _ x = r • value _ x
    rw [value_ofChart,value_ofChart]
    change fderiv ℝ (r • value φ) x v = _
    rw [fderiv_const_smul ((value_smooth φ).differentiable (by simp) _)]
    rfl

theorem ordinary_value (v : L) (φ : Test e Ω) (x : L) :
    value (ordinary v φ) x = fderiv ℝ (value φ) x v :=
  by simp [value,ordinary,ofChart]

noncomputable def weakOrd (e : ExpChart G L) (Ω : Set G) (v : L) : End ℂ (Functional e Ω) where
  toFun F := -(F.comp (ordinary v))
  map_add' := by
    intro F H
    exact LinearMap.ext fun _ => neg_add _ _
  map_smul' := by
    intro c F
    exact LinearMap.ext fun _ => (smul_neg c _).symm

theorem weakOrd_apply (v : L) (F : Functional e Ω) (φ : Test e Ω) :
    weakOrd e Ω v F φ = -F (ordinary v φ) := rfl

end QINilpotent.PaperII.Weak
