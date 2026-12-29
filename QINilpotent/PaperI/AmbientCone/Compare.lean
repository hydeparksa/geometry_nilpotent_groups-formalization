module

public import QINilpotent.PaperI.AmbientCone.Compact

/-! At an infinite scale the additive error disappears and bounded input families have bounded images. -/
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

include ht

theorem limit_le (hx : Views P l t u x) (hz : Views Q l t a z)
    (control : ∀ j, Controls P Q A (u j) (a j)) :
    gauge Q z ≤ A * gauge P x := by
  have he := ((hx.gauge ht).add (tendsto_nhdsWithin_iff.mp ht).1).const_mul (A:ℝ)
  rw [add_zero] at he
  refine le_of_tendsto_of_tendsto (hz.gauge ht) he ?_
  filter_upwards [ht.eventually self_mem_nhdsWithin] with j hj
  refine (mul_le_mul_of_nonneg_left (control j) (show 0 < t j from hj).le).trans ?_
  exact le_of_eq (by ring)

theorem displacement_le (hx : Views P l t u x) (hy : Views P l t v y)
    (hz : Views Q l t a z) (hw : Views Q l t b w)
    (control : ∀ j, Controls P Q A ((u j)⁻¹*v j) ((a j)⁻¹*b j)) :
    between Q z w ≤ A * between P x y :=
  limit_le ht (hx.inverse.mul ht hy) (hz.inverse.mul ht hw) control

theorem views_image (hx : Views P l t u x)
    (control : ∀ j, Controls P Q A (u j) (a j)) : ∃ z, Views Q l t a z := by
  refine views_of_bound ht (R := A * (gauge P x + 1 + 1)) ?_
  filter_upwards [hx.bound ht,ht.eventually self_mem_nhdsWithin,
    (tendsto_nhdsWithin_iff.mp ht).1.eventually (ge_mem_nhds zero_lt_one)]
    with j hu hs hr
  refine (mul_le_mul_of_nonneg_left (control j) (show 0 < t j from hs).le).trans ?_
  rw [mul_left_comm,mul_add,mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add hu hr) A.coe_nonneg

end QINilpotent.PaperI.Geometry
