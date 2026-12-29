module

public import QINilpotent.PaperII.ShortRows.Calculus
public import Mathlib.Data.Multiset.DershowitzManna

/-! Replace one letter by any collection of earlier letters. The multiset order formalises the induction on arbitrarily high horizontal powers. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff

variable {ι : Type*}

def heights (r : ι → ℕ) (l : List ι) : Multiset ℕ := l.map r

theorem earlier (r : ι → ℕ) (u v w : List ι) (j : ι) (d : ∀ i ∈ w, r i < r j) :
    Multiset.IsDershowitzMannaLT (heights r (u++v++w)) (heights r (u++j::v)) := by
  refine ⟨heights r (u++v),heights r w,{r j},by simp,?_,?_,?_⟩
  · simp [heights]
  · simp only [heights,List.map_append,List.map_cons]
    rw [add_comm,← Multiset.coe_singleton,Multiset.coe_add,Multiset.coe_eq_coe]
    exact List.perm_middle
  intro y m
  obtain ⟨i,b,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp m)
  exact ⟨_,Multiset.mem_singleton_self _,d i b⟩

theorem induction_rows {P : List ι → Prop} (r : ι → ℕ)
    (step : ∀ l : List ι, (∀ u j v, l = u++j::v → ∀ w : List ι,
      (∀ i ∈ w, r i < r j) → P (u++v++w)) → P l) (l : List ι) : P l := by
  have t := InvImage.wf (heights r) Multiset.wellFounded_isDershowitzMannaLT
  refine t.induction l fun q h => step q ?_
  rintro u j v rfl w d
  exact h _ (earlier r u v w j d)

end QINilpotent.PaperII.Short
