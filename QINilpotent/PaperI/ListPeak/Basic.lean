module

public import QINilpotent.PaperI.ListLevel.Estimate

/-! Finite maxima in the ordered Hilbert space, with zero included. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y z : Hilbert μ} {f g : ι → Hilbert μ} {s : Finset ι}

section Lattice

variable {E : Type*} [SemilatticeSup E] [Zero E] {w : ι → E} {a : E}

local instance : Std.Commutative ((· ⊔ ·) : E → E → E) := ⟨sup_comm⟩
local instance : Std.Associative ((· ⊔ ·) : E → E → E) := ⟨sup_assoc⟩

def peak (s : Finset ι) (w : ι → E) := s.fold ((· ⊔ ·) : E → E → E) 0 w

@[simp] theorem peak_empty : peak ∅ w = 0 := Finset.fold_empty

theorem peak_insert [DecidableEq ι] {i : ι} (h : i ∉ s) :
    peak (insert i s) w = w i ⊔ peak s w := Finset.fold_insert h

theorem peak_le (h : 0 ≤ a) (b : ∀ i ∈ s, w i ≤ a) : peak s w ≤ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [peak_empty] using h
  | insert i s hi ih =>
    rw [peak_insert hi]
    exact sup_le (b i (by simp)) (ih fun j hj => b j (Finset.mem_insert_of_mem hj))

theorem peak_nonneg (s : Finset ι) (w : ι → E) : 0 ≤ peak s w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [peak_empty,le_refl]
  | insert i s hi ih => rw [peak_insert hi]; exact ih.trans le_sup_right

theorem le_peak (w : ι → E) {i : ι} (h : i ∈ s) : w i ≤ peak s w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | insert j s hj ih =>
    rw [peak_insert hj]
    rcases Finset.mem_insert.mp h with rfl|e
    · exact le_sup_left
    · exact (ih e).trans le_sup_right

end Lattice

theorem peak_ae (s : Finset ι) (f : ι → Hilbert μ) :
    ⇑(peak s f) =ᵐ[μ] fun ω => peak s (fun i => f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [peak_empty]; exact Lp.coeFn_zero ℝ 2 μ
  | insert i s hi ih =>
    simp only [peak_insert hi]
    filter_upwards [Lp.coeFn_sup (f i) (peak s f),ih] with ω eq h
    rw [eq,Pi.sup_apply,h]

theorem peak_moments {w : ι → Ω → ℝ} (m : ∀ i ∈ s, HasMoments μ (w i)) :
    HasMoments μ (fun ω => peak s (fun i => w i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [peak_empty]; exact fun _ _ => MemLp.zero
  | insert i s hi ih =>
    simp only [peak_insert hi]
    exact fun p ht => (m i (by simp) p ht).sup
      (ih (fun j hj => m j (Finset.mem_insert_of_mem hj)) p ht)

theorem peak_measurable {w : ι → Ω → ℝ} (m : ∀ i ∈ s, Measurable (w i)) :
    Measurable (fun ω => peak s (fun i => w i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [peak_empty]; exact measurable_const
  | insert i s hi ih =>
    simp only [peak_insert hi]
    exact (m i (by simp)).sup (ih (fun j hj => m j (Finset.mem_insert_of_mem hj)))

end QINilpotent.PaperI.Transfer
