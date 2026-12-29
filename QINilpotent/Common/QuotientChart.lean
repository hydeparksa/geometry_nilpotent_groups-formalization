module

public import QINilpotent.Common.Congruence
public import Mathlib.Topology.Algebra.Group.Quotient

/-! The quotient by a closed normal subgroup associated to an ideal
has the quotient vector space as its exponential chart. Smoothness
follows by choosing any linear section of the vector space quotient. -/
@[expose] public section
namespace QINilpotent
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {N : Submodule ℝ L}

theorem continuous_section (N : Submodule ℝ L) [IsClosed (N : Set L)] :
    ∃ j : (L ⧸ N) →L[ℝ] L, ∀ x, N.mkQ (j x) = x := by
  obtain ⟨j,hj⟩ := N.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr N.mkQ_surjective)
  exact ⟨j.toContinuousLinearMap,fun x => LinearMap.congr_fun hj x⟩

namespace CentralFiltration
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {e : ExpChart G L} {S : Subgroup G} {c : ℕ} (C : CentralFiltration e c)
    (h : e.ideal N) (m : e.matches S N)

def quotientHomeo : (L ⧸ N) ≃ₜ (G ⧸ S) where
  toEquiv := Quotient.congr e.exp.toEquiv fun x y =>
    ⟨fun a => Quotient.exact ((C.exp_quotient_eq h m x y).mpr (Quotient.sound a)),
      fun a => Quotient.exact ((C.exp_quotient_eq h m x y).mp (Quotient.sound a))⟩
  continuous_toFun := N.isQuotientMap_mkQ.continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp e.exp.continuous)
  continuous_invFun := (QuotientGroup.isQuotientMap_mk S).continuous_iff.mpr
    (N.mkQL.continuous.comp e.exp.symm.continuous)

theorem quotientHomeo_mk (x : L) : C.quotientHomeo h m (N.mkQ x) = (e.exp x : G ⧸ S) := rfl
theorem quotientHomeo_symm_mk (x : G) :
    (C.quotientHomeo h m).symm x = N.mkQ (e.exp.symm x) := rfl

variable [S.Normal] [IsClosed (N : Set L)]

theorem quotient_product_smooth :
    let E := C.quotientHomeo h m
    ContDiff ℝ ∞ (fun p : (L ⧸ N) × (L ⧸ N) => E.symm (E p.1 * E p.2)) := by
  let E := C.quotientHomeo h m
  obtain ⟨j,hj⟩ := continuous_section N
  have eq (x y : L ⧸ N) : E.symm (E x * E y) = N.mkQL (e.product (j x,j y)) := by
    conv =>
      lhs
      rw [← hj x,← hj y]
    unfold E
    rw [quotientHomeo_mk,quotientHomeo_mk,← QuotientGroup.mk_mul]
    rfl
  change ContDiff ℝ ∞ (fun p : (L ⧸ N) × (L ⧸ N) => E.symm (E p.1 * E p.2))
  simp only [eq]
  exact N.mkQL.contDiff.comp (C.smooth.comp
    ((j.contDiff.comp contDiff_fst).prodMk (j.contDiff.comp contDiff_snd)))

def quotient : ExpChart (G ⧸ S) (L ⧸ N) where
  exp := C.quotientHomeo h m
  zero := by
    change C.quotientHomeo h m (N.mkQ 0) = _
    rw [quotientHomeo_mk,e.zero,QuotientGroup.mk_one]
  line := by
    intro x s t
    obtain ⟨y,rfl⟩ := N.mkQ_surjective x
    rw [← map_smul,← map_smul,← map_smul,quotientHomeo_mk,quotientHomeo_mk,quotientHomeo_mk,
      e.line,QuotientGroup.mk_mul]
  smooth := (C.quotient_product_smooth h m).differentiable (by simp) _

theorem quotient_smooth : ContDiff ℝ ∞ (C.quotient h m).product :=
  C.quotient_product_smooth h m

theorem quotient_exp (x : L) : (C.quotient h m).exp (N.mkQ x) = (e.exp x : G ⧸ S) := rfl
theorem quotient_log (x : G) :
    (C.quotient h m).exp.symm x = N.mkQ (e.exp.symm x) := rfl

theorem quotient_ad (x y : L) :
    (C.quotient h m).ad (N.mkQ x) (N.mkQ y) = N.mkQ (e.ad x y) := by
  let f := QuotientGroup.mk' S
  have hc : Continuous f := QuotientGroup.continuous_mk
  have eq (v : L) : e.logHom (C.quotient h m) f hc v = N.mkQ v := by
    change N.mkQ (e.exp.symm (e.exp v)) = _
    rw [e.exp.symm_apply_apply]
  have a := ExpChart.logHom_ad C.smooth (C.quotient_smooth h m) f hc x y
  simpa only [eq] using a.symm

end CentralFiltration
end QINilpotent
