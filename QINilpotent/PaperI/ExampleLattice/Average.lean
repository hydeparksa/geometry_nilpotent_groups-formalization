module

public import QINilpotent.PaperI.ExampleLattice.Motion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! A one-coordinate law sufficient for the area computations. No independence of the coordinates is required. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Lattice
open Module Set Filter Topology
open Heis Paths MeasureTheory Cuts Mark Real
open scoped RealInnerProductSpace ENNReal NNReal

theorem descend {E : Type*} [TopologicalSpace E] {f : H → E} (h : Continuous f)
    (per : ∀ a ∈ Γ, ∀ g, f (a*g) = f g) :
    Continuous (f ∘ rep) ∧ ∀ g, f (rep (proj g)) = f g := by
  have he (g : H) : f (rep (proj g)) = f g := by
    have ht := per _ (coset.mp (proj_rep (proj g))) g
    rwa [inv_mul_cancel_right] at ht
  exact ⟨onto.continuous_iff.mpr (by simpa only [Function.comp_def,he] using h),he⟩

def Uniform (μ : Measure Ω) (i : ℕ) :=
  ∀ (f : Space → ℝ), Continuous f → ∀ g,
    (∫ s, f (shift (s i) g) ∂μ) = ∫ s, f (s i) ∂μ

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {i : ℕ}

theorem uniform {A : Twist} {T : System μ} (h : T.shift = A.motion.act)
    (surj : Function.Surjective (A.atScale i)) : Uniform μ i := by
  intro f hf g
  obtain ⟨x,rfl⟩ := surj g
  have he := integral_map (μ := μ) (T.mp x).measurable.aemeasurable
    (hf.comp (continuous_apply i)).aestronglyMeasurable
  rw [(T.mp x).map_eq] at he
  rw [h] at he
  exact he.symm

theorem frac_integral (ψ : ℝ → ℝ) (a : ℝ) :
    (∫ t in Ico (0:ℝ) 1, ψ (Int.fract (a+t))) = ∫ t in Ico (0:ℝ) 1, ψ t := by
  let f (t : ℝ) := ψ (Int.fract t)
  have hp : Function.Periodic f 1 := fun t => by simp [f]
  have h : (∫ t in Ico (0:ℝ) 1, f t) = ∫ t in Ico (0:ℝ) 1, ψ t :=
    setIntegral_congr_fun measurableSet_Ico (fun _ ht => congrArg ψ (Int.fract_eq_self.mpr ht))
  rw [← h]
  change (∫ t in Ico (0:ℝ) 1, f (a+t)) = _
  simp only [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_comp_add_left,add_zero]
  simpa only [zero_add] using hp.intervalIntegral_add_eq a 0

theorem average (h : Uniform μ i) {f : Space → ℝ} (hf : Continuous f)
    (ψ : ℝ → ℝ) (he : ∀ g, f (proj g) = ψ (Int.fract g.y)) :
    (∫ s, f (s i) ∂μ) = ∫ y in Ico (0:ℝ) 1, ψ y := by
  let F (t : ℝ) (s : Ω) := f (shift (s i) (e.exp (t • Y)))
  have hc : Continuous (Function.uncurry F) := by
    unfold F Function.uncurry
    fun_prop
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Ico 0 1)).prod μ) := by
    rw [← Measure.restrict_univ (μ := μ),Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_univ)).mono_set (Set.prod_mono Ico_subset_Icc_self le_rfl)
  have h₁ (t) : (∫ s, F t s ∂μ) = ∫ s, f (s i) ∂μ := h _ hf _
  have h₂ (s) : (∫ t in Ico (0:ℝ) 1, F t s) = ∫ t in Ico (0:ℝ) 1, ψ t := by
    simp only [F,shift_rep,he,H.mul_y,expY]
    exact frac_integral ψ _
  have hh := integral_integral_swap (f := F) hi
  simp only [h₁,h₂] at hh
  simpa [measureReal_def,Real.volume_Ico] using hh

theorem two_average (h : Uniform μ i) {f : Space → ℝ} (hf : Continuous f)
    (u : H) (ψ : ℝ → ℝ)
    (he : ∀ g, f (proj g) + f (proj (g*u)) = 2 * ψ (Int.fract g.y)) :
    (∫ s, f (s i) ∂μ) = ∫ y in Ico (0:ℝ) 1, ψ y := by
  let G (x : Space) := f x + f (shift x u)
  have hc : Continuous (fun x => f (shift x u)) := by fun_prop
  have hh := average h (f := G) (hf.add hc) (fun y => 2 * ψ y) (by
    intro g; unfold G; rw [shift_proj]; exact he _)
  have hi {x : Space → ℝ} (hx : Continuous x) : Integrable (fun s : Ω => x (s i)) μ :=
    integrableOn_univ.mp ((hx.comp (continuous_apply i)).continuousOn.integrableOn_compact
      isCompact_univ)
  unfold G at hh
  rw [integral_add (hi hf) (hi hc),h _ hf,integral_const_mul] at hh
  linarith

end QINilpotent.PaperI.Examples.Lattice
