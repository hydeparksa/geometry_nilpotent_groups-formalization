module

public import QINilpotent.PaperI.FlagRigidity.Difference

/-! An open polynomial test for a frame with prescribed zero entries to respect a filtration. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {ι : Type*} {t : Triple V Z}
namespace Balance
variable (p : Balance t) {e : Basis ι ℝ V}

theorem localise [FiniteDimensional ℝ V] [Fintype ι] (he : Adapted e p.b.val) :
    ∃ f : (ι → V) → ℝ, PolynomialMap f ∧ f e ≠ 0 ∧
      ∀ u, f u ≠ 0 → (∀ i j k, (i,j,k) ∈ p.forbidden e → t.T (u i) (u j) (u k) = 0) →
        u ∈ p.columns e := by
  obtain ⟨P,mem,fix⟩ := p.project e
  have pe : P e = e := fix e (fun _ => le_rfl)
  let A := fun u => P.prod (p.diff e P u)
  have inj : Function.Injective (A e) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro L h
    have q : P L = 0 := congrArg Prod.fst h
    have r : p.diff e P e L = 0 := congrArg Prod.snd h
    suffices L ∈ p.columns e from (fix L this).symm.trans q
    apply p.largest_drop he L
    intro i j k a
    have z := congrFun r ⟨(i,j,k),a⟩
    simpa only [diff,LinearMap.coe_mk,AddHom.coe_mk,pe,Pi.zero_apply] using z
  obtain ⟨f,hf,nf,sep⟩ := injective_test (A := A) (p.poly_diff e P) inj
  refine ⟨f,hf,nf,fun u n h => ?_⟩
  have eq : A u (u - P u) = A u 0 := by
    rw [map_zero]
    apply Prod.ext
    · change P (u - P u) = 0
      rw [map_sub,fix _ (mem u),sub_self]
    · change p.diff e P u (u - P u) = 0
      funext a
      rw [diff_sub,h _ _ _ a.property,p.vanish_columns (mem u) a.property,sub_self]
      rfl
  exact (sub_eq_zero.mp (sep u n eq)).symm ▸ mem u

end Balance

end QINilpotent.PaperI.Flag
