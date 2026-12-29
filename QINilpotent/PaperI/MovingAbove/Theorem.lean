module

public import QINilpotent.PaperI.MovingAbove.Gradient
public import QINilpotent.PaperI.MovingScales.Theorem

/-! The upper endpoint of the ordered moment calculation is a product of first-layer coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (W : Free.Model V n)
    [MeasurableSpace W.G] [BorelSpace W.G] (μ : Measure W.G)
    [IsHaarMeasure μ] [IsInvInvariant μ] [IsMulRightInvariant μ]

variable [FiniteDimensional ℝ V]
    {R : ℕ → ℝ} (pos : ∀ i, 0 < R i)

open Radii

variable {m : ℕ} {F : ℕ → Fin m → W.G → ℝ}
    (p : Fin m → Dual ℝ V) (X : Fin m → V)
    (lip : ∀ i, ∃ K : ℝ≥0, ∀ j, LipschitzWith K (F j i))
    (lim : ∀ i x, Tendsto (fun j => (R j)⁻¹ * F j i (W.D.δ (R j) x))
      atTop (𝓝 (character W (p i) x)))

include pos lip lim

theorem upper_limit (χ φ : Mollifier W.e μ) (d k : ℕ) :
    Tendsto (fun j => joint W μ χ.test φ.test X (F j) (R j) (high d (R j) k))
      atTop (𝓝 (∏ i, p i (X i))) := by
  choose L hL using lip
  choose A a₀ a using fun i => grad_bound W μ φ.test (X i) (L i)
  obtain ⟨B,hB,b⟩ := upper_constant A
  have he : test μ χ.test (fun _ => ∏ i, p i (X i)) = ∏ i, p i (X i) := by
    rw [test_const,χ.mass,one_mul]
  rw [← he]
  simp only [joint,weight,high_eq]
  let r (i : Fin m) := ((2:ℝ)^k)^i.val / ((2:ℝ)^k)^d
  have hr (i : Fin m) : 0 < r i := by unfold r; positivity
  apply test_tendsto μ _ (b := fun _ => B^(Finset.univ : Finset (Fin m)).card) _ continuous_const
  · intro j z
    refine prod_bound _ fun i _ => ?_
    exact (a i (hL i j) (mul_pos (pos j) (hr i)) _).trans (b i)
  · intro z
    apply tendsto_finsetProd
    intro i _
    exact grad_limit W μ pos (hL i) (lim i) φ (hr i) _ _
  · intro j
    apply continuous_finsetProd
    intro i _
    exact (smoothAt_grad W μ (mul_pos (pos j) (hr i)) (hL i j).continuous φ.test
      (X i)).deriv.comp (W.D.continuous (pos j))

end QINilpotent.PaperI.Moving
