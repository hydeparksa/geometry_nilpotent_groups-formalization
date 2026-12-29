module

public import QINilpotent.PaperI.Attainment.Relative

/-! The nonlinear part of a translated logarithm improves central agreement by one stage. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {m : ℕ} (D : CentralFiltration d m)
namespace Cocycle
variable {N J : Submodule ℝ M} {x y u v s t : M} {i : ℕ} (hN : d.ideal N)

include D

theorem translate_raises (a b : M) (h : x-y ∈ D.stage i) :
    (changeLog d (a,x,b) - x) - (changeLog d (a,y,b) - y) ∈ D.stage (i+1) := by
  have ha := D.product_error (by simp : -a - -a ∈ D.stage i) h
  have he : d.product (-a,x) - d.product (-a,y) ∈ D.stage i := by
    convert (D.stage i).add_mem (D.nested (Nat.le_succ i) ha) h using 1
    abel
  have hb := D.product_error he (by simp : b-b ∈ D.stage i)
  unfold changeLog
  convert (D.stage (i+1)).add_mem hb ha using 1
  abel

include hN

theorem change_mod (hu : u-s ∈ N) (hx : x-y ∈ N) (hv : v-t ∈ N) :
    changeLog d (u,x,v) - changeLog d (s,y,t) ∈ N := by
  exact D.product_congr hN (D.product_congr hN
    (by simpa only [neg_sub_neg,neg_sub] using N.neg_mem hu) hx) hv

theorem translate_mod (hu : u-s ∈ N) (hx : x-y ∈ N ⊔ D.stage i) (hv : v-t ∈ N) :
    (changeLog d (u,x,v) - x) - (changeLog d (s,y,t) - y) ∈ N ⊔ D.stage (i+1) := by
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp hx
  have h₁ : x - (y+b) ∈ N := by rw [sub_add_eq_sub_sub,← e,add_sub_cancel_right]; exact ha
  have h₂ : (y+b) - y ∈ D.stage i := by simpa using hb
  have hr := N.sub_mem (change_mod D hN hu h₁ hv) h₁
  convert Submodule.add_mem _ (Submodule.mem_sup_left hr)
    (Submodule.mem_sup_right (translate_raises D s t h₂)) using 1
  abel

end Cocycle

end QINilpotent.PaperI.Scaling
