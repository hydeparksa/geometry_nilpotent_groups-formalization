module

public import QINilpotent.PaperI.KernelRank.Pencil

/-! If a character is nonzero on the kernel of a maximal-rank map,
appending it as a row strictly increases the rank. This strict inequality
persists locally on every pencil, which is the continuity needed in §15. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Filter Topology


namespace Kernels

variable {Q U W V : Type*} [AddCommGroup Q] [Module ℝ Q]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    {B : Q →ₗ[ℝ] U →ₗ[ℝ] W} {q : Q}

omit [FiniteDimensional ℝ W] in
theorem rank_prod (f : U →ₗ[ℝ] W) (x : U →ₗ[ℝ] V) :
    finrank ℝ f.range < finrank ℝ (f.prod x).range ↔ ¬f.ker ≤ x.ker := by
  have a := f.finrank_range_add_finrank_ker
  have b := (f.prod x).finrank_range_add_finrank_ker
  rw [LinearMap.ker_prod] at b
  constructor
  · intro h hle
    rw [inf_eq_left.mpr hle] at b
    omega
  intro h
  have lt := Submodule.finrank_lt_finrank_of_lt
    (show f.ker ⊓ x.ker < f.ker from lt_of_le_of_ne inf_le_left (mt inf_eq_left.mp h))
  omega

variable [FiniteDimensional ℝ V]

theorem Generic.avoid (h : Generic B q) {x : U →ₗ[ℝ] V} (ne : ¬(B q).ker ≤ x.ker)
    (r : Q) : ∀ᶠ t : ℝ in 𝓝 0, Generic B (q+t • r) ∧ ¬(B (q+t • r)).ker ≤ x.ker := by
  have grow := rank_along ((B q).prod x) ((B r).prod (0 : U →ₗ[ℝ] V))
  filter_upwards [h.along B r,grow] with t gen ge
  refine ⟨gen,(rank_prod _ _).mp ?_⟩
  have he : (B (q+t • r)).prod x = (B q).prod x + t • (B r).prod (0 : U →ₗ[ℝ] V) := by
    ext u <;> simp
  rw [he]
  exact ((h _).trans_lt ((rank_prod _ _).mpr ne)).trans_le ge

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] in
theorem perturb {z : Q →ₗ[ℝ] V} (nz : z ≠ 0) (q : Q) (P : Q → Prop)
    (good : ∀ r : Q, ∀ᶠ t : ℝ in 𝓝 0, P (q+t • r)) : ∃ r : Q, P r ∧ z r ≠ 0 := by
  by_cases h : z q = 0
  · obtain ⟨r,hr⟩ := Function.ne_iff.mp (show ⇑z ≠ (0 : Q → V) from
      fun hz => nz (LinearMap.ext (congrFun hz)))
    have ne : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
    obtain ⟨t,ht,hp⟩ := (ne.and (eventually_nhdsWithin_of_eventually_nhds (good r))).exists
    refine ⟨_,hp,?_⟩
    rw [map_add,map_smul,h,zero_add]
    exact smul_ne_zero ht hr
  have g : P (q + (0:ℝ) • (0:Q)) := (good 0).self_of_nhds
  exact ⟨q,by simpa using g,h⟩

end Kernels

end QINilpotent.PaperI
