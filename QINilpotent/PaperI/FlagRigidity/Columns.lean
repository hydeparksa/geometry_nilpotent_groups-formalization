module

public import QINilpotent.PaperI.FlagRigidity.Drop

/-! Project arbitrary columns onto those preserving each of the prescribed levels. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {ι : Type*} {t : Triple V Z}
namespace Balance
variable (p : Balance t) {e : Basis ι ℝ V}

def columns (e : Basis ι ℝ V) : Submodule ℝ (ι → V) where
  carrier := {u | ∀ i, p.b.val (e i) ≤ p.b.val (u i)}
  zero_mem' := fun _ => (p.b.top _).trans p.b.zero.ge
  add_mem' := fun a b i => (le_min (a i) (b i)).trans (p.b.add _ _)
  smul_mem' := fun c _ a i => (a i).trans (p.b.scale c _)

theorem mem_columns {u : ι → V} :
    u ∈ p.columns e ↔ ∀ i, p.b.val (e i) ≤ p.b.val (u i) := Iff.rfl

theorem vanish_columns {u : ι → V} (h : u ∈ p.columns e) {i j k : ι}
    (f : (i,j,k) ∈ p.forbidden e) : t.T (u i) (u j) (u k) = 0 := by
  apply p.above
  exact lt_of_lt_of_le f (add_le_add (h i) (mul_le_mul_of_nonneg_left
    (add_le_add (p.mono (h j)) (p.mono (h k))) p.pos.le))

theorem project (e : Basis ι ℝ V) :
    ∃ P : (ι → V) →ₗ[ℝ] (ι → V),
      (∀ u, P u ∈ p.columns e) ∧ (∀ u ∈ p.columns e, P u = u) := by
  let S := p.columns e
  obtain ⟨r,q⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  refine ⟨S.subtype.comp r,fun u => (r u).property,fun u hu => ?_⟩
  let v : S := ⟨u,hu⟩
  have a : r (S.subtype v) = v := LinearMap.congr_fun q v
  exact congrArg S.subtype a

end Balance

end QINilpotent.PaperI.Flag
