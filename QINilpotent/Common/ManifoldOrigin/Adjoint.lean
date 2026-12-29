module

public import QINilpotent.Common.ManifoldOrigin.Based

/-! Inversion and right conjugation in the derivative at the identity. -/
@[expose] public section
namespace QINilpotent.SmoothExp
open Filter Topology Set Module
open scoped ContDiff
open scoped Manifold
open Bundle Manifold Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
variable {x : F} {f h : F → G} {u : F → E}
variable {A B : F →L[ℝ] E}

namespace Origin
variable (o : Origin E G)

noncomputable def adj (g : G) : E →L[ℝ] E :=
  fderiv ℝ (fun u => o.coord (g⁻¹ * o.point u * g)) 0

theorem conj_smooth (g : G) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun z => g⁻¹ * o.point z * g) 0 :=
  (contMDiffAt_const.mul o.at_zero).mul contMDiffAt_const

theorem adj_has (g : G) :
    o.Based (fun u => g⁻¹ * o.point u * g) 0 (o.adj g) :=
  o.based (o.conj_smooth g) (by rw [o.zero,mul_one,inv_mul_cancel])

namespace Based
variable {o : Origin E G}

theorem inv (a : o.Based f x A) : o.Based (fun z => (f z)⁻¹) x (-A) := by
  obtain ⟨B,h⟩ : ∃ B, o.Based (fun z => (f z)⁻¹) x B :=
    ⟨_,o.based a.smooth.inv (by rw [a.one,inv_one])⟩
  have b := (a.mul h).has
  simp only [mul_inv_cancel] at b
  have k := b.unique (hasFDerivAt_const _ _)
  have e : B = -A := by rw [eq_neg_iff_add_eq_zero,add_comm,k]
  rwa [← e]

theorem conj (a : o.Based f x A) (g : G) :
    o.Based (fun z => g⁻¹ * f z * g) x ((o.adj g).comp A) := by
  refine ⟨by rw [a.one,mul_one,inv_mul_cancel],
    (contMDiffAt_const.mul a.smooth).mul contMDiffAt_const,?_⟩
  have b : HasFDerivAt (fun z => o.coord (g⁻¹ * o.point z * g))
      (o.adj g) (o.coord (f x)) := by rw [a.one,o.unit]; exact (o.adj_has _).has
  refine (b.comp x a.has).congr_of_eventuallyEq ?_
  filter_upwards [a.back] with z h
  simp only [Function.comp_apply,h]

end Based
end Origin

end QINilpotent.SmoothExp
