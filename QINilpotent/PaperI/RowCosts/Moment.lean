module

public import QINilpotent.PaperI.ConjugationPower.Descend

/-! Finite sums and scalar multiples in the Hilbert space moment convention. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y : Hilbert μ} {p : ℝ≥0∞}

theorem All.smul (h : All x) (t : ℝ) : All (t • x) :=
  fun _ hp => (memLp_congr_ae (Lp.coeFn_smul t x)).mpr ((h _ hp).const_smul t)

theorem All.zero : All (0 : Hilbert μ) :=
  fun _ _ => (memLp_congr_ae (Lp.coeFn_zero _ _ _)).mpr MemLp.zero

theorem size_smul (p : ℝ≥0∞) (t : ℝ) (x : Hilbert μ) : size p (t • x) = |t| * size p x :=
  (lp_ae _ (Lp.coeFn_smul t x)).trans (lp_scalar _ t _)

theorem size_neg (p : ℝ≥0∞) (x : Hilbert μ) : size p (-x) = size p x :=
  (lp_ae _ (Lp.coeFn_neg x)).trans (lpNorm_neg _ _ _)

theorem size_diff (hx : All x) (hy : All y) (hp : 1 ≤ p) (ht : p ≠ ∞) :
    |size p x - size p y| ≤ size p (x-y) := by
  have hh := size_add (hx.sub hy) hp ht y
  have he := size_sub hx hp ht (x-y)
  rw [sub_add_cancel] at hh
  rw [sub_sub_cancel] at he
  rw [abs_le]
  constructor <;> linarith

variable {ι : Type*} {s : Finset ι} {z : ι → Hilbert μ}

theorem All.sum (h : ∀ i ∈ s, All (z i)) : All (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem size_sum (hp : 1 ≤ p) (ht : p ≠ ∞) (h : ∀ i ∈ s, All (z i)) :
    size p (∑ i ∈ s, z i) ≤ ∑ i ∈ s, size p (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero p]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (size_add (h i (by simp)) hp ht _).trans
      (add_le_add le_rfl (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Allowance.sum {K : ι → ℝ≥0∞ → ℝ} (h : ∀ i ∈ s, Allowance (K i)) :
    Allowance (fun p => ∑ i ∈ s, K i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _ le_rfl
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem PolyMoments.allowance (h : PolyMoments μ x) : Allowance (fun p => size p x) :=
  ⟨fun _ => positive _ _,h.cost⟩

end QINilpotent.PaperI.Scaling
