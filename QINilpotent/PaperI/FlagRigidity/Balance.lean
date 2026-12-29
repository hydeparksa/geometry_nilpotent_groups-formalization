module

public import QINilpotent.PaperI.FlagRigidity.Levels

/-! The auxiliary weights may omit jumps of the first-slot filtration. Equality witnesses can be taken from any adapted basis. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {ι : Type*} {t : Triple V Z}

structure Balance (t : Triple V Z) where
  θ : ℝ
  pos : 0 < θ
  lt : θ < 1
  b : Height V
  a : V → ℝ
  gap : ∀ x y, a x - a y ≤ max 0 (b.val x - b.val y)
  upper : ∀ {x y z}, t.T x y z ≠ 0 → b.val x + θ * (a y + a z) ≤ 1
  detect : ∀ x, b.val x < 1 → ∃ y z, t.T x y z ≠ 0 ∧ b.val x + θ * (a y + a z) = 1

theorem Adapted.witness {e : Basis ι ℝ V} {w : V → ℝ} (h : Adapted e w)
    (L : V →ₗ[ℝ] Z) {x : V} (n : L x ≠ 0) : ∃ i, w x ≤ w (e i) ∧ L (e i) ≠ 0 := by
  by_contra! a
  apply n
  suffices Submodule.span ℝ (e '' {i | w x ≤ w (e i)}) ≤ L.ker from this (h.span x)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,m,rfl⟩
  exact a i m

namespace Balance
variable (p : Balance t) {e : Basis ι ℝ V}

theorem mono {x y : V} (h : p.b.val x ≤ p.b.val y) : p.a x ≤ p.a y := by
  have t := p.gap x y
  rw [max_eq_left (sub_nonpos.mpr h)] at t
  exact sub_nonpos.mp t

theorem above {x y z : V} (h : 1 < p.b.val x + p.θ * (p.a y + p.a z)) :
    t.T x y z = 0 := by
  by_contra n
  exact h.not_ge (p.upper n)

theorem detect_basis (he : Adapted e p.b.val) (x : V) (hx : p.b.val x < 1) :
    ∃ j k, t.T x (e j) (e k) ≠ 0 ∧ p.b.val x + p.θ * (p.a (e j) + p.a (e k)) = 1 := by
  obtain ⟨y,z,n,d⟩ := p.detect x hx
  obtain ⟨j,u,nj⟩ := he.witness ((t.T x).flip z) (x := y) n
  obtain ⟨k,v,nk⟩ := he.witness (t.T x (e j)) (x := z) nj
  refine ⟨j,k,nk,le_antisymm (p.upper nk) ?_⟩
  exact d.ge.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add (p.mono u) (p.mono v)) p.pos.le) _)

end Balance

end QINilpotent.PaperI.Flag
