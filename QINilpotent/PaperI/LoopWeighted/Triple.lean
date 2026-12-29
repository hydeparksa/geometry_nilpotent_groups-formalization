module

public import QINilpotent.PaperI.LoopWeighted.Family

/-! The tensor weight sum bounds each endpoint cubic. -/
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

theorem Coordinates.triple (c : Coordinates T ι) (x y z : U) :
    T.T x y z = ∑ i, ∑ j, ∑ k,
      (c.r i x * c.r j y * c.r k z) * T.T (c.e i) (c.e j) (c.e k) := by
  rw [c.first]
  apply Finset.sum_congr rfl
  intro i _
  rw [c.middle,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [c.last,Finset.mul_sum,Finset.mul_sum]
  simp only [mul_assoc]

theorem Priced.triple (h : Priced μ B c p f) (j : Priced μ B c q g) (l : Priced μ B c r k)
    (hd : ∀ i j k, T.T (c.e i) (c.e j) (c.e k) ≠ 0 → p i + q j + r k ≤ d) :
    ScalarCost μ B d (fun n y ω => T.T (f n y ω) (g n y ω) (k n y ω)) := by
  have he (n : ℕ) (y : Z) (ω : Ω) := c.triple (f n y ω) (g n y ω) (k n y ω)
  rw [funext fun n => funext fun y => funext (he n y)]
  exact ScalarCost.sum Finset.univ fun i _ => ScalarCost.sum Finset.univ fun i' _ =>
    ScalarCost.sum Finset.univ fun i'' _ =>
      ScalarCost.mul_right _ (fun h₀ =>
        (((h i).mul (j i')).mul (l i'')).raise (hd i i' i'' h₀))

theorem Priced.endpoint (h : Priced μ B c p f) (j : Priced μ B c p g)
    (hd : ∀ i j k, T.T (c.e i) (c.e j) (c.e k) ≠ 0 → p i + p j + p k ≤ d) :
    ScalarCost μ B d (fun n y ω => primitiveTerm T (f n y ω) (g n y ω)) :=
  ((h.triple h j hd).div 3).add ((j.triple h j hd).div 6)

end QINilpotent.PaperI.Loops
