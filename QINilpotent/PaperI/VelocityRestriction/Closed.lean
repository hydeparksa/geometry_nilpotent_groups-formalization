module

public import QINilpotent.PaperI.VelocityRestriction.Ideal

/-! If the velocity on a line is ideal-valued, so is the logarithm at the endpoint. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ}
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d} (v : F.Velocity e θ)
variable (D : CentralFiltration d m) {N : Submodule ℝ M} (hN : d.ideal N)
    {a : L} (h : ∀ᵐ ω ∂μ, rep (θ a) ω ∈ N)

include v D hN

include h in
theorem Velocity.log_mem : ∀ᵐ ω ∂μ, F.b (e.exp a) ω ∈ N := by
  let c := finBasis ℝ (M ⧸ N)
  have he (i) : ∀ᵐ ω ∂μ, c.coord i (N.mkQ (F.b (e.exp a) ω)) = 0 := by
    let l := (c.coord i).comp N.mkQ
    have hr := F.row_ae l (e.exp a)
    rw [v.row_zero D hN h l (fun x hx => by
      dsimp only [l,LinearMap.comp_apply]
      rw [show N.mkQ x = 0 from
        (Submodule.Quotient.mk_eq_zero N).mpr hx,map_zero])] at hr
    exact hr.symm.trans (Lp.coeFn_zero ℝ 2 μ)
  filter_upwards [ae_all_iff.mpr he] with ω hw
  apply (Submodule.Quotient.mk_eq_zero N).mp
  apply c.repr.injective
  rw [map_zero]
  exact Finsupp.ext hw

theorem Velocity.subgroup_mem {U : Submodule ℝ L} {J : Subgroup G} (mJ : e.matches J U)
    (inner : ∀ x ∈ U, ∀ᵐ ω ∂μ, rep (θ x) ω ∈ N) (g : J) :
    ∀ᵐ ω ∂μ, F.b g.val ω ∈ N := by
  have hh := v.log_mem D hN (inner _ ((mJ.log g.val).mpr g.property))
  rwa [e.exp.apply_symm_apply] at hh

end Cocycle

end QINilpotent.PaperI.Scaling
