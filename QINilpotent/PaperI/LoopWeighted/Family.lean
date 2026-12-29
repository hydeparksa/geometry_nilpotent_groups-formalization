module

public import QINilpotent.PaperI.LoopRows.Coordinates
public import QINilpotent.PaperI.AreaWeighted.Active

/-! Bounds on individual measured coordinates control finite tensor sums with different exponents in each input. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]
variable {Ω Z : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : Set Z} {c : Coordinates T ι}
    {f g k : ℕ → Z → Ω → U} {p q r : ι → ℝ} {a d : ℝ}

def Priced (μ : Measure Ω) (B : Set Z) (c : Coordinates T ι) (p : ι → ℝ)
    (f : ℕ → Z → Ω → U) :=
  ∀ i, ScalarCost μ B (p i) (fun n y ω => c.r i (f n y ω))

namespace Priced

theorem function (h : Priced μ B c p f) (l : Dual ℝ U)
    (hz : ∀ x ∈ T.common, l x = 0) (hd : ∀ i, l (c.e i) ≠ 0 → p i ≤ d) :
    ScalarCost μ B d (fun n y ω => l (f n y ω)) := by
  rw [funext fun n => funext fun y => funext fun ω => c.expand l hz (f n y ω)]
  exact ScalarCost.sum Finset.univ fun i _ =>
    ScalarCost.mul_right _ (fun h₀ => (h i).raise (hd i h₀))

theorem pair (h : Priced μ B c p f) (j : Priced μ B c q g) (l : U →ₗ[ℝ] Dual ℝ U)
    (h₁ : ∀ x ∈ T.common, ∀ y, l x y = 0)
    (h₂ : ∀ y ∈ T.common, ∀ x, l x y = 0)
    (hd : ∀ i k, l (c.e i) (c.e k) ≠ 0 → p i + q k ≤ d) :
    ScalarCost μ B d (fun n y ω => l (f n y ω) (g n y ω)) := by
  have he (x y : U) : l x y =
      ∑ i, ∑ k, (c.r i x * c.r k y) * l (c.e i) (c.e k) := by
    refine (c.expand (l.flip y) (fun x hx => h₁ x hx y) x).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.flip_apply,c.expand (l (c.e i)) (fun z hz => h₂ z hz _),Finset.mul_sum]
    simp only [mul_assoc]
  rw [funext fun n => funext fun y => funext fun ω => he (f n y ω) (g n y ω)]
  exact ScalarCost.sum Finset.univ fun i _ => ScalarCost.sum Finset.univ fun k _ =>
    ScalarCost.mul_right _ (fun h₀ => ((h i).mul (j k)).raise (hd _ _ h₀))

end Priced

end QINilpotent.PaperI.Loops
