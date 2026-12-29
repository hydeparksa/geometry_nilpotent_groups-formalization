module

public import QINilpotent.PaperI.TransportPositive.Highest

/-! Pass to a relation supported on pointwise fixed vectors modulo the radical. At each step the maximum possible length of a surviving word decreases. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {L : Type*} {ρ : L → Module.End ℝ U}
variable {ι : Type*} [Fintype ι] {u : ι → U} {k : ℕ}

theorem Compatible.fixed_relation (h : Compatible T ρ)
    (hu : Traces.Condition T u) (nz : ∃ j, u j ∉ radical T) :
    ∃ v : ι → U, Traces.Condition T v ∧ (∃ j, v j ∉ radical T) ∧
      ∀ a j, ρ a (v j) ∈ radical T := by
  classical
  obtain ⟨k,hk⟩ := h.nilpotent
  have stop (l : List L) (hl : k ≤ l.length) (j : ι) :
      (l.map ρ).prod (u j) ∈ radical T := by
    rw [hk _ hl,LinearMap.zero_apply]
    exact (radical T).zero_mem
  clear hk
  induction k generalizing u with
  | zero =>
    obtain ⟨j,hj⟩ := nz
    exact (hj (by simpa using stop [] le_rfl j)).elim
  | succ k ih =>
    by_cases ok : ∀ a j, ρ a (u j) ∈ radical T
    · exact ⟨u,hu,nz,ok⟩
    push Not at ok
    obtain ⟨a,j,hj⟩ := ok
    let P := fun n : ℕ => ∃ j, (ρ a ^ n) (u j) ∉ radical T
    let m := Nat.findGreatest P (k+1)
    have one : P 1 := ⟨j,by rwa [pow_one]⟩
    have hm : 1 ≤ m := Nat.le_findGreatest (by omega) one
    have pm : P m := Nat.findGreatest_spec (by omega) one
    have kill (n : ℕ) (hn : m < n) (j : ι) : (ρ a ^ n) (u j) ∈ radical T := by
      by_cases small : n ≤ k+1
      · exact of_not_not fun z => (Nat.findGreatest_is_greatest (P := P) hn small) ⟨j,z⟩
      simpa using stop (List.replicate n a) (by simp; omega) j
    apply ih (h.highest hu a kill) pm
    intro l hl j
    simpa only [List.map_append,List.map_replicate,List.prod_append,List.prod_replicate,
      mul_apply_eq_comp] using stop (l ++ List.replicate m a)
        (by rw [List.length_append,List.length_replicate]; omega) j

end QINilpotent.PaperI.Transport
