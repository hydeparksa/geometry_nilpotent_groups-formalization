module

public import QINilpotent.PaperI.OrderedHidden.Coordinates

/-! Only the two coordinates of a single diagonal block enter its second
reading. All other coordinates can keep the raw height. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Filter Topology


namespace Exterior
open Ordered Loops

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (A : Diagonal T ι) (j : ι)

noncomputable def price (x p d : ℝ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun l => if l = j then x else d) (fun l => if l = j then p else d)

theorem fits_pair {x p d : ℝ} (lt : x+p < d) (k l : ι ⊕ ι)
    (ne : T.T (A.e j) (A.coordinates.e k) (A.coordinates.e l) ≠ 0) :
    price j x p d k + price j x p d l < d := by
  rcases k with k|k <;> rcases l with l|l
  · exact (ne (A.vanish j k l)).elim
  · change T.T (A.e j) (A.e k) (A.s l) ≠ 0 at ne
    rw [A.last,A.xe,A.xe] at ne
    by_cases h : l = j
    · subst l
      by_cases r : j = k
      · subst k
        simpa [price] using lt
      simp [r] at ne
    simp [h] at ne
  · change T.T (A.e j) (A.s k) (A.e l) ≠ 0 at ne
    rw [T.skew,A.last,A.xe,A.xe] at ne
    by_cases h : k = j
    · subst k
      by_cases r : j = l
      · subst l
        simpa [price,add_comm] using lt
      simp [r] at ne
    simp [h] at ne
  apply (ne _).elim
  change T.T (A.e j) (A.s k) (A.s l) = 0
  rw [A.last,A.xs,mul_zero]

def both := (A.x j).ker ⊓ (A.p j).ker

theorem slot_zero {x : U} (hx : x ∈ both A j) : slot T (A.e j) x = 0 := by
  apply LinearMap.ext
  intro v
  rw [slot_apply,A.row,LinearMap.mem_ker.mp hx.1,LinearMap.mem_ker.mp hx.2,LinearMap.zero_apply]
  ring

theorem split {x : U} (hx : x ∈ (A.x j).ker) :
    x - A.p j x • A.s j ∈ both A j := by
  constructor
  · change A.x j _ = 0
    rw [map_sub,map_smul,A.xs,smul_zero,sub_zero]
    exact hx
  change A.p j _ = 0
  rw [map_sub,map_smul,A.ps,ite_eq_left rfl,smul_eq_mul,mul_one,sub_self]

end Exterior

end QINilpotent.PaperI
