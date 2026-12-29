module

public import QINilpotent.PaperI.AreaAffine.Tests

/-! Compact families of left translates have uniformly bounded ordinary derivatives. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {φ : Kernel e} {B : Set G}

noncomputable def translate (law : smoothLaw e) (g : G) (φ : Kernel e) : Kernel e :=
  ⟨fun y => φ.val (g⁻¹*y),law.translate (test_smooth φ) g⁻¹,(test_compact φ).comp_homeomorph
    (Homeomorph.mulLeft g⁻¹),subset_univ _⟩

theorem translate_val (law : smoothLaw e) (g : G) (φ : Kernel e) (y : G) :
    (translate law g φ).val y = φ.val (g⁻¹ * y) := rfl

theorem translate_support (law : smoothLaw e) (hB : IsCompact B) (φ : Kernel e) :
    ∃ K : Set L, IsCompact K ∧ ∀ g ∈ B, Supported K (translate law g φ) := by
  let f (z : G × G) := e.exp.symm (z.1*z.2)
  let K := f '' (B ×ˢ tsupport φ.val)
  have hc : Continuous f := e.exp.symm.continuous.comp (continuous_fst.mul continuous_snd)
  have hk : IsCompact K := (hB.prod (test_compact φ).isCompact).image hc
  refine ⟨K,hk,fun g hg => closure_minimal ?_ hk.isClosed⟩
  intro x hx
  have he : g⁻¹ * e.exp x ∈ Function.support φ.val := hx
  exact ⟨(g,g⁻¹ * e.exp x),⟨hg,subset_tsupport _ he⟩,by simp [f]⟩

universe u v

theorem partial_jet_aux {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {Y : Type*} {E : Type (max u v)} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : L → Y → E} {K : Set L} {A : Set Y}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hK : IsCompact K) (hA : IsCompact A) (n : ℕ) :
    ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ A, ‖iteratedFDeriv ℝ n (fun z => f z y) x‖ ≤ C := by
  induction n generalizing E with
  | zero =>
    obtain ⟨C,h⟩ := (hK.prod hA).exists_bound_of_continuousOn hf.continuous.continuousOn
    exact ⟨C,fun x hx y hy => by rw [norm_iteratedFDeriv_zero]; exact h (x,y) ⟨hx,hy⟩⟩
  | succ n ih =>
    let g (x : L) (y : Y) := fderiv ℝ (fun z => f z y) x
    have hg : ContDiff ℝ ∞ (Function.uncurry g) :=
      (hf.comp (contDiff_snd.prodMk contDiff_fst.snd)).fderiv contDiff_fst (by simp)
    obtain ⟨C,h⟩ := ih hg
    refine ⟨C,fun x hx y hy => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv]
    exact h x hx y hy

theorem partial_jet_bound {Y E : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : L → Y → E} {K : Set L} {A : Set Y}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hK : IsCompact K) (hA : IsCompact A) (n : ℕ) :
    ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ A, ‖iteratedFDeriv ℝ n (fun z => f z y) x‖ ≤ C := by
  cases n with
  | zero =>
    obtain ⟨C,h⟩ := (hK.prod hA).exists_bound_of_continuousOn hf.continuous.continuousOn
    exact ⟨C,fun x hx y hy => by rw [norm_iteratedFDeriv_zero]; exact h (x,y) ⟨hx,hy⟩⟩
  | succ n =>
    let g (x : L) (y : Y) := fderiv ℝ (fun z => f z y) x
    have hg : ContDiff ℝ ∞ (Function.uncurry g) :=
      (hf.comp (contDiff_snd.prodMk contDiff_fst.snd)).fderiv contDiff_fst (by simp)
    obtain ⟨C,h⟩ := partial_jet_aux (E := L →L[ℝ] E) hg hK hA n
    refine ⟨C,fun x hx y hy => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv]
    exact h x hx y hy
end QINilpotent.PaperI.Areas
