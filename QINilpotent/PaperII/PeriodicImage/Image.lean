module

public import QINilpotent.PaperII.PeriodicImage.Data

/-! Evaluation respects parity. The image of each positive layer is stable under the old matrices. -/
@[expose] public section
namespace QINilpotent.PaperII.PeriodicModel
open Module Set LieAlgebra
open Serre

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [DecidableEq ι]
    {A : Datum ι} {s : Chevalley K A L} {D : Pair K L} {o : ι} {i j : Node o}
    {d : ι → ℤ} {u v : Positive K A} {x y z a b : L} {n m : ℤ}
namespace Model
variable (h : Model D s o) (f : Evaluation s)
include h

theorem word (w : Word (gen K A) d u) : f.map u ∈ D.part (d o) := by
  induction w with
  | letter j =>
    rw [f.letter]
    by_cases b : j = o
    · simpa [b] using h.extra
    simpa [Ne.symm b] using h.letter ⟨j,b⟩
  | bracket _ _ a b => rw [LieHom.map_lie]; exact D.part_lie a b

theorem slice_image (m : u ∈ slice K A d) : f.map u ∈ D.part (d o) :=
  piece_le (N := (D.part (d o)).comap f.map.toLinearMap) (fun _ w => h.word f w) m

theorem image (m : u ∈ layer K A o n) : f.map u ∈ D.part n := by
  refine block_le (N := (D.part n).comap f.map.toLinearMap) (fun d e x k => ?_) m
  rw [← e]
  exact h.slice_image f k

theorem total_image (u : Positive K A) : f.map u ∈ D.k ⊔ D.P := by
  let S := D.k ⊔ D.P
  refine by_degree (fun z => f.map z ∈ S) ?_
    (by rw [map_zero]; exact S.zero_mem) ?_ u
  · intro d x k
    have m := h.slice_image f k
    unfold Pair.part at m
    split at m
    · exact Submodule.mem_sup_left m
    exact Submodule.mem_sup_right m
  · intro x y a b
    rw [map_add]
    exact S.add_mem a b

theorem stable [Fintype ι] (p : 0 < n) (k : a ∈ D.k) :
    ∀ x ∈ (layer K A o n).map f.map.toLinearMap,
      ⁅a,x⁆ ∈ (layer K A o n).map f.map.toLinearMap := by
  let S := (layer K A o n).map f.map.toLinearMap
  refine h.induction (fun z => ∀ x ∈ S, ⁅z,x⁆ ∈ S) ?_ ?_ ?_ ?_ ?_ ?_ k
  · rintro i _ ⟨u,m,rfl⟩
    exact ⟨_,layer_step i m,by change f.map ⁅_,_⁆ = ⁅_,f.map u⁆; rw [LieHom.map_lie,f.letter]⟩
  · rintro i _ ⟨u,m,rfl⟩
    refine ⟨_,down_block (· = n) i m,?_⟩
    change f.map ((lowering K A i.val).value u) = ⁅s.Y i.val,f.map u⁆
    rw [f.raising,coeff_upper i (layer_le p m),zero_smul,add_zero]
  · intro x _
    rw [zero_lie]; exact S.zero_mem
  · intro a b ha hb x hx
    rw [add_lie]; exact S.add_mem (ha x hx) (hb x hx)
  · intro t a g x hx
    rw [smul_lie]; exact S.smul_mem t (g x hx)
  · intro a b _ _ ha hb x hx
    rw [lie_lie]; exact S.sub_mem (ha _ (hb x hx)) (hb _ (ha x hx))

end Model

end QINilpotent.PaperII.PeriodicModel
