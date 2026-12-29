module

public import QINilpotent.PaperI.AmbientCone.Compare

/-! The coarse lower bound controls moving preimages of every target point. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

open Scaling
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c}
    (P : Split C)
variable {I : Type*} {l : Ultrafilter I} {t : I → ℝ} (ht : Tendsto t (l : Filter I) (𝓝[>] 0))
    {u v : I → G} {x y : L}
variable {P}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m}
    {Q : Split D} {a b : I → H} {z w : M} {A J R : ℝ≥0}
variable {f : I → G → H} (hf : ∀ j, Comparison P Q A J R (f j))

include ht

theorem views_close {r : ℝ} (hx : Views P l t u x)
    (bound : ∀ j, extent P ((u j)⁻¹*v j) ≤ r) : Views P l t v x := by
  have he : Tendsto (fun j => t j * extent P ((u j)⁻¹*v j)) (l : Filter I) (𝓝 0) := by
    have hh := (tendsto_nhdsWithin_iff.mp ht).1.mul_const r
    rw [zero_mul] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
    · filter_upwards [ht.eventually self_mem_nhdsWithin] with j hj
      exact mul_nonneg (show 0 < t j from hj).le (extent_nonneg _ _)
    · filter_upwards [ht.eventually self_mem_nhdsWithin] with j hj
      exact mul_le_mul_of_nonneg_left (bound j) (show 0 < t j from hj).le
  obtain ⟨y,hy⟩ := views_of_bound (P := P) (u := fun j => (u j)⁻¹*v j) ht
    (he.eventually (ge_mem_nhds zero_lt_one))
  have hz := gauge_eq_zero P (tendsto_nhds_unique (hy.gauge ht) he)
  subst y
  simpa only [P.prod_right,mul_inv_cancel_left] using hx.mul ht hy

include hf

theorem image_exists (hx : Views P l t u x) :
    ∃ z, Views Q l t (fun j => f j (u j)) z := by
  apply views_image (A := A) ht hx
  intro j
  simpa only [(hf j).based,inv_one,one_mul] using (hf j).upper 1 (u j)

theorem preimage_exists (z : M) :
    ∃ (u : I → G) (x : L), Views P l t u x ∧ Views Q l t (fun j => f j (u j)) z := by
  choose v hv using fun j => (hf j).dense (Cocycle.arg Q (t j) z)
  have he := views_close ht (v := fun j => f j (v j)) (views_arg ht Q z) hv
  obtain ⟨x,hx⟩ := views_image (A := J) (Q := P) (a := v) ht he fun j => by
    simpa only [(hf j).based,inv_one,one_mul] using (hf j).lower 1 (v j)
  exact ⟨v,x,hx,he⟩

end QINilpotent.PaperI.Geometry
