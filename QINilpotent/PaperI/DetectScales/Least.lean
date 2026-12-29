module

public import QINilpotent.PaperI.DetectScales.Aspect

/-! A non-zero tensor supplies a coordinate of least weight, strictly below weight one. Its reading is unaffected by removing the common kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r t R : ℝ} {a s : ℚ} {j : ι} {x : V}

structure LeastWeight (j : ι) : Prop where
  minimal : ∀ i, f.w j ≤ f.w i
  strict : f.w j < 1

theorem least_weight [Fintype ι] (h : τ.T ≠ 0) : ∃ j, LeastWeight f j := by
  have he : ∃ i j k, τ.T (f.e i) (f.e j) (f.e k) ≠ 0 := by
    by_contra! hz
    exact h (f.e.ext fun i => f.e.ext fun j => f.e.ext fun k => hz i j k)
  obtain ⟨i,j,k,n⟩ := he
  obtain ⟨l,_,hl⟩ := Finset.exists_min_image Finset.univ f.w ⟨i,Finset.mem_univ _⟩
  have hm (r : ι) := hl r (Finset.mem_univ _)
  exact ⟨l,hm,by linarith [hm i,hm j,hm k,f.upper n]⟩

theorem coord_piece (j : ι) (x : V) :
    f.e.coord j (piece f (f.w j) x) = f.e.coord j x := by
  classical
  have g : (f.e.coord j).comp (piece f (f.w j)) = f.e.coord j := by
    refine f.e.ext fun k => ?_
    rw [LinearMap.comp_apply,piece_basis]
    split
    · rfl
    next n =>
      have ne : k ≠ j := fun e => n (e ▸ rfl)
      simp [Basis.coord_apply,ne]
  exact LinearMap.congr_fun g x

variable {f}

theorem LeastWeight.coord_clean (h : LeastWeight f j) (x : V) :
    f.e.coord j (clean f x) = f.e.coord j x := by
  have he := f.first_le (τ.common_le_first (clean_diff f x))
  have eq := piece_layer f (f.w j) he
  rw [ite_eq_right h.strict.ne'] at eq
  have g := coord_piece f j (x-clean f x)
  rw [eq,map_zero,map_sub,eq_comm,sub_eq_zero] at g
  exact g.symm

end QINilpotent.PaperI.Geometry
