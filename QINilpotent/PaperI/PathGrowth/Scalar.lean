module

public import QINilpotent.PaperI.PathAlgebra.Actual
public import QINilpotent.PaperI.WordScaling.Coordinates

/-! Uniform polynomial moment bounds over paths of bounded length. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : I → ℝ} {a b : ℝ} {f g : I → Ω → ℝ}

structure WithPower (μ : Measure Ω) (r : I → ℝ) (a : ℝ) (f : I → Ω → ℝ) : Prop where
  all : ∀ i, HasMoments μ (f i)
  estimate : ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧
    ∀ i R, 1 ≤ R → r i ≤ R → ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → lpNorm (f i) p μ ≤ K p * R ^ a

namespace WithPower

theorem congr (h : WithPower μ r a f) (eq : ∀ i, f i =ᵐ[μ] g i) : WithPower μ r a g := by
  obtain ⟨K,hK,k⟩ := h.estimate
  exact ⟨fun i => (h.all i).congr (eq i),K,hK,
    fun i R hR hi p hp ht => (lp_ae _ (eq i)).ge.trans (k i R hR hi p hp ht)⟩

theorem raise (h : WithPower μ r a f) (le : a ≤ b) : WithPower μ r b f := by
  obtain ⟨K,hK,k⟩ := h.estimate
  exact ⟨h.all,K,hK,fun i R hR hi p hp ht => (k i R hR hi p hp ht).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR le) (hK.nonneg p))⟩

theorem move (h : WithPower μ r a f) {J : Type*} {s : J → ℝ} (t : J → I)
    (le : ∀ j, r (t j) ≤ s j) : WithPower μ s a (fun j => f (t j)) := by
  obtain ⟨K,hK,k⟩ := h.estimate
  exact ⟨fun j => h.all _,K,hK,fun j R hR hj => k _ R hR ((le j).trans hj)⟩

theorem shift (h : WithPower μ r a f) {σ : I → Ω → Ω}
    (mp : ∀ i, MeasurePreserving (σ i) μ μ) :
    WithPower μ r a (fun i ω => f i (σ i ω)) := by
  obtain ⟨K,hK,k⟩ := h.estimate
  exact ⟨fun i => (h.all i).shift (mp i),K,hK,
    fun i R hR hi p hp ht => (lp_shift _ (h.all i) (mp i)).le.trans (k i R hR hi p hp ht)⟩

end WithPower

end QINilpotent.PaperI.Detection
