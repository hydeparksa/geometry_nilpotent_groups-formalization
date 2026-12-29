module

public import QINilpotent.PaperI.FlagRigidity.Adapted
public import QINilpotent.Common.Triple

/-! Finite filtrations and the upper subspaces in adapted coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {ι : Type*}

structure Height (V : Type*) [AddCommGroup V] [Module ℝ V] where
  val : V → ℝ
  finite : (Set.range val).Finite
  top : ∀ x, val x ≤ 1
  zero : val 0 = 1
  add : ∀ x y, min (val x) (val y) ≤ val (x + y)
  scale : ∀ (c : ℝ) x, val x ≤ val (c • x)

namespace Height
variable (b : Height V)

def level (r : ℝ) (hr : r ≤ 1) : Submodule ℝ V where
  carrier := {x | r ≤ b.val x}
  zero_mem' := by change r ≤ b.val 0; rw [b.zero]; exact hr
  add_mem' := fun {x y} u v => le_trans (le_min u v) (b.add x y)
  smul_mem' := fun c x u => le_trans u (b.scale c x)

theorem mem_level {r : ℝ} {hr : r ≤ 1} {x : V} :
    x ∈ b.level r hr ↔ r ≤ b.val x := Iff.rfl

theorem level_span {e : Basis ι ℝ V} (he : Adapted e b.val) (r : ℝ) (hr : r ≤ 1) :
    b.level r hr = Submodule.span ℝ (e '' {i | r ≤ b.val (e i)}) := by
  apply le_antisymm
  · intro x hx
    refine Submodule.span_mono ?_ (he.span x)
    exact Set.image_mono fun i hi => (b.mem_level.mp hx).trans hi
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,m,rfl⟩
    exact m

theorem of_columns {e : Basis ι ℝ V} (he : Adapted e b.val) (L : V →ₗ[ℝ] V)
    (h : ∀ i, b.val (e i) ≤ b.val (L (e i))) (x : V) : b.val x ≤ b.val (L x) := by
  let R := b.level (b.val x) (b.top x)
  suffices Submodule.span ℝ (e '' {i | b.val x ≤ b.val (e i)}) ≤ R.comap L from
    this (he.span x)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hx,rfl⟩
  exact le_trans hx (h i)

end Height

end QINilpotent.PaperI.Flag
