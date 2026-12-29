module

public import QINilpotent.Common.Lower

/-! The additive group realises every vector space of generators in class one. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open scoped ContDiff

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

def additive : ExpChart (Multiplicative V) V where
  exp := Homeomorph.ofAdd
  zero := rfl
  line v s t := congrArg Multiplicative.ofAdd (add_smul s t v)
  smooth := (contDiff_fst.add contDiff_snd : ContDiff ℝ ∞ (fun p : V × V => p.1 + p.2))
    |>.differentiable (by simp) _

theorem additive_smooth : ContDiff ℝ ∞ (additive V).product :=
  contDiff_fst.add contDiff_snd

theorem additive_ad (x y : V) : (additive V).ad x y = 0 := by
  have h (g : Multiplicative V) : (additive V).Ad g y = y := by
    apply (additive V).exp.injective
    rw [ExpChart.exp_Ad,mul_comm g,mul_inv_cancel_right]
  have der := ExpChart.ad_deriv_apply (additive_smooth V) x y
  simp only [h] at der
  exact der.unique (hasDerivAt_const _ _)

def abelian {c : ℕ} (hc : 0 < c) : CentralFiltration (additive V) c where
  smooth := additive_smooth V
  stage n := if n = 0 then ⊤ else ⊥
  start := ite_eq_left rfl
  stop := ite_eq_right hc.ne'
  nested := by
    intro m n h
    by_cases hn : n = 0
    · subst n
      rw [Nat.eq_zero_of_le_zero h]
    · simp [hn]
  lower := by
    intro x p y _
    rw [additive_ad]
    exact Submodule.zero_mem _

end QINilpotent.PaperI.Geometry.Free
