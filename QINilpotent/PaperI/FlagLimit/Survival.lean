module

public import QINilpotent.PaperI.FlagLimit.Leading

/-! The limiting tensor has the original asymmetric upper bound and agrees with the full tensor on each original equality test. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {ι : Type*} {t : Triple V Z}
namespace Frame
variable (f : Frame t ι)

theorem leading_upper {x y z : V} (n : f.leading.T x y z ≠ 0) :
    f.d.b.val x + f.θ * (f.d.b.val y + f.d.b.val z) ≤ 1 := by
  obtain ⟨i,a,u⟩ := f.fits.witness ((f.leading.T.flip y).flip z) (x := x) n
  obtain ⟨j,b,v⟩ := f.fits.witness ((f.leading.T (f.e i)).flip z) (x := y) u
  obtain ⟨k,c,m⟩ := f.fits.witness (f.leading.T (f.e i) (f.e j)) (x := z) v
  have h : t.T (f.e i) (f.e j) (f.e k) ≠ 0 := by
    intro w
    exact m (by simp [leading_basis,w])
  exact (add_le_add a (mul_le_mul_of_nonneg_left (add_le_add b c) f.d.pos.le)).trans
    (f.d.upper h)

theorem survive {x : V} {j k : ι}
    (eq : f.d.b.val x + f.θ * (f.d.b.val (f.e j) + f.d.b.val (f.e k)) = 1) :
    f.leading.T x (f.e j) (f.e k) = t.T x (f.e j) (f.e k) := by
  let L := ((f.leading.T - t.T).flip (f.e j)).flip (f.e k)
  suffices L x = 0 from sub_eq_zero.mp this
  by_contra n
  obtain ⟨i,a,u⟩ := f.fits.witness L n
  have nz : t.T (f.e i) (f.e j) (f.e k) ≠ 0 := by
    intro v
    apply u
    change f.leading.T (f.e i) (f.e j) (f.e k) - t.T (f.e i) (f.e j) (f.e k) = 0
    simp [leading_basis,v]
  have e := f.keep (le_antisymm (f.d.upper nz) (eq.ge.trans (add_le_add_left a _)))
  apply u
  change f.leading.T (f.e i) (f.e j) (f.e k) - t.T (f.e i) (f.e j) (f.e k) = 0
  simp [leading_basis,e]

theorem witnesses (x : V) (h : f.d.b.val x < 1) :
    ∃ j k, f.leading.T x (f.e j) (f.e k) ≠ 0 ∧
      f.d.b.val x + f.θ * (f.d.b.val (f.e j) + f.d.b.val (f.e k)) = 1 := by
  obtain ⟨j,k,n,e⟩ := f.d.balance.detect_basis f.fits x h
  exact ⟨j,k,by rw [f.survive e]; exact n,e⟩

noncomputable def leadingScale : Asymmetric f.leading f.θ where
  pos := f.d.pos
  lt := f.d.lt
  b := f.d.b
  positive := f.d.positive
  upper := f.leading_upper
  detect x h := by
    obtain ⟨j,k,n,d⟩ := f.witnesses x h
    exact ⟨f.e j,f.e k,n,d⟩

theorem first_eq : f.leading.first = t.first := by
  ext x
  rw [← f.leadingScale.top_iff,← f.d.top_iff]
  rfl

end Frame

end QINilpotent.PaperI.Flag
