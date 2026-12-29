module

public import QINilpotent.PaperI.ConjugationPower.Isolate

/-! At the chosen length every other term of the representation polynomial has a strict gain. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G : Type*} [Group G] {D : Subgroup G} {w : G → ℝ≥0∞ → ℝ}
variable [TopologicalSpace G] [IsTopologicalGroup G] {L : Type*}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    (C : CentralFiltration e c)
    {U : Submodule ℝ L}  {A q : ℝ} {b : ℕ}
variable {k : ℕ} {Y : ℕ → L} {v : ℕ → ℝ → ℝ≥0∞ → ℝ}
variable (H : Comparison e D U w k Y v)
variable (hb : b < k) (hA : 0 < A) (cheap : ∀ i ∈ (Finset.range k).erase b, Cheaper e w Y v b A i)

include hA cheap

omit [IsTopologicalGroup G] in
theorem output_error (hq : 1 ≤ q) :
    Below (A+b) (fun r p =>
      ∑ i ∈ (Finset.range k).erase b, (q*r)^i * v i (r^A) p) := by
  apply Below.sum (u := fun i r p => (q*r)^i * v i (r^A) p)
  intro i hi
  obtain ⟨u,hu,hi'⟩ := (cheap i hi).2
  have hq' : 0 ≤ q := by linarith
  have hh := ((hu.reparametrise hA.le).power i).scale (by positivity : 0 ≤ q^i)
  apply (hh.below hi').mono
  intro r _ p _ _
  rw [Real.rpow_natCast,mul_pow,mul_assoc]

omit [IsTopologicalGroup G] in
theorem output_close {B : ℝ} {K : ℝ≥0∞ → ℝ} (hK : Allowance K)
    (test : ∀ t : ℝ, 1 ≤ t → ∀ s : ℝ, 1 ≤ s → ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
      |w (e.exp (expansion k Y t s)) p - t^b * v b s p| ≤
        K p * t^B + ∑ j ∈ (Finset.range k).erase b, t^j * v j s p)
    (hB : B < A+b) (hq : 1 ≤ q) :
    CloseAt (A+b) (fun r => w (e.exp (expansion k Y (q*r) (r^A))))
      (fun r p => (q*r)^(b:ℝ) * v b (r^A) p) := by
  have hq' : 0 ≤ q := by linarith
  have ht : Cost B (fun r p => K p * (q*r)^B) := by
    refine ⟨_,hK.scale (Real.rpow_nonneg hq' B),fun r hr p _ _ => ?_⟩
    dsimp only
    rw [Real.mul_rpow hq' (by linarith : 0 ≤ r)]
    exact le_of_eq (by ring)
  apply ((ht.below hB).add (output_error hA cheap hq)).mono
  intro r hr p hp he
  dsimp only
  rw [Real.rpow_natCast]
  exact test _ (one_le_mul_of_one_le_of_one_le hq hr) _ (Real.one_le_rpow hr hA.le) _ hp he

end QINilpotent.PaperI.Scaling
