module

public import QINilpotent.Common.Congruence

/-! A subgroup corresponding to a linear subspace inherits a smooth
exponential chart. Its bracket is the restriction of the ambient one. -/
@[expose] public section
namespace QINilpotent
open scoped ContDiff

variable {L M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ L]

theorem subspace_smooth {N : Submodule ℝ L} {f : M → N}
    (h : ContDiff ℝ ∞ (fun x => (f x).val)) : ContDiff ℝ ∞ f := by
  obtain ⟨p,hp⟩ := N.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have eq (x : M) : p.toContinuousLinearMap (f x).val = f x := LinearMap.congr_fun hp (f x)
  exact (funext eq) ▸ (p.toContinuousLinearMap.contDiff.comp h)

namespace ExpChart.matches
variable {G : Type*} [Group G] [TopologicalSpace G]
    {e : ExpChart G L} {S : Subgroup G} {N : Submodule ℝ L}
    (m : e.matches S N)

def subspace : N ≃ₜ S := e.exp.subtype (fun x => (m x).symm)

variable (law : ContDiff ℝ ∞ e.product)

include law in
theorem subspace_product_smooth :
    ContDiff ℝ ∞ (fun p : N × N => m.subspace.symm (m.subspace p.1 * m.subspace p.2)) :=
  subspace_smooth (law.comp ((N.subtypeL.contDiff.comp contDiff_fst).prodMk
    (N.subtypeL.contDiff.comp contDiff_snd)))

def restrict : ExpChart S N where
  exp := m.subspace
  zero := Subtype.ext e.zero
  line x a b := Subtype.ext (e.line x.val a b)
  smooth := (m.subspace_product_smooth law).differentiable (by simp) _

theorem restrict_smooth : ContDiff ℝ ∞ (m.restrict law).product :=
  m.subspace_product_smooth law

theorem restrict_exp (x : N) : ((m.restrict law).exp x).val = e.exp x.val := rfl
theorem restrict_log (g : S) : ((m.restrict law).exp.symm g).val = e.exp.symm g.val := rfl

variable [IsTopologicalGroup G]

theorem restrict_ad (x y : N) :
    ((m.restrict law).ad x y).val = e.ad x.val y.val := by
  have eq (v : N) : (m.restrict law).logHom e S.subtype continuous_subtypeVal v = v.val :=
    e.exp.symm_apply_apply _
  have h := logHom_ad (m.restrict_smooth law) law S.subtype continuous_subtypeVal x y
  simpa only [eq] using h

end ExpChart.matches
end QINilpotent
