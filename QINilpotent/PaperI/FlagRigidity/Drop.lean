module

public import QINilpotent.PaperI.FlagRigidity.Balance

/-! The largest drop argument of Paper I §6, with a possibly coarser scale in the last two slots. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {ι : Type*} {t : Triple V Z}
namespace Balance
variable (p : Balance t) {e : Basis ι ℝ V}

def forbidden (e : Basis ι ℝ V) : Set (ι × ι × ι) :=
  {u | 1 < p.b.val (e u.1) + p.θ * (p.a (e u.2.1) + p.a (e u.2.2))}

theorem largest_drop [Fintype ι] (he : Adapted e p.b.val) (L : ι → V)
    (h : ∀ i j k, (i,j,k) ∈ p.forbidden e →
      t.T (L i) (e j) (e k) + t.T (e i) (L j) (e k) + t.T (e i) (e j) (L k) = 0)
    (s : ι) : p.b.val (e s) ≤ p.b.val (L s) := by
  by_contra! a
  let d := fun i => p.b.val (e i) - p.b.val (L i)
  obtain ⟨i,m⟩ := maximise (Set.finite_range d) s
  have pos : 0 < d i := (sub_pos.mpr a).trans_le (m s)
  have drop (l : ι) : p.θ * (p.a (e l) - p.a (L l)) < d i :=
    (mul_le_mul_of_nonneg_left ((p.gap _ _).trans (max_le pos.le (m l))) p.pos.le).trans_lt
      (mul_lt_of_lt_one_left pos p.lt)
  have hi : p.b.val (L i) < p.b.val (e i) := sub_pos.mp pos
  obtain ⟨j,k,n,w⟩ := p.detect_basis he (L i) (hi.trans_le (p.b.top _))
  have f : (i,j,k) ∈ p.forbidden e := w.ge.trans_lt (add_lt_add_left hi _)
  have dj := drop j
  have dk := drop k
  dsimp only [d] at dj dk
  have z := h i j k f
  rw [p.above (x := e i) (y := L j) (z := e k) (by linarith),
    p.above (x := e i) (y := e j) (z := L k) (by linarith),add_zero,add_zero] at z
  exact n z

end Balance

end QINilpotent.PaperI.Flag
