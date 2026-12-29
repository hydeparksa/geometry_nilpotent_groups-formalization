module

public import QINilpotent.PaperI.FlagLimit.Layers

/-! The last slot at weight one is unchanged. At weight one half cyclicity forces a detecting pair of weights one half and one. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {ι : Type*} {t : Triple V Z}
namespace Frame
variable (f : Frame t ι)

theorem full_slot {z : V} (h : z ∈ f.layer 1) (x y : V) :
    f.leading.T x y z = t.T x y z := by
  suffices turn f.leading.T z = turn t.T z from
    LinearMap.congr_fun (LinearMap.congr_fun this x) y
  refine f.e.ext fun i => f.e.ext fun j => ?_
  change f.leading.T (f.e i) (f.e j) z = t.T (f.e i) (f.e j) z
  have a := f.in_layer (i := i) rfl
  have b := f.in_layer (i := j) rfl
  rw [f.leading_layers a b h]
  split
  · rfl
  next n =>
    symm
    exact f.above_two a b h (lt_of_le_of_ne (by linarith [(f.bounds i).1,(f.bounds j).1])
      (Ne.symm n))

theorem common_eq : f.leading.common = t.common := by
  ext z
  constructor
  · intro h
    have m := f.leading.common_le_first h
    rw [f.first_eq] at m
    intro x y
    rw [← f.full_slot (f.first_le m)]
    exact h x y
  · intro h x y
    rw [f.full_slot (f.first_le (t.common_le_first h))]
    exact h x y

theorem pair_weights {x : V} (h : x ∈ f.layer (1/2)) {j k : ι}
    (n : f.leading.T x (f.e j) (f.e k) ≠ 0)
    (e : f.d.b.val x + f.θ * (f.d.b.val (f.e j) + f.d.b.val (f.e k)) = 1)
    (m : f.leading.T (f.e j) (f.e k) x ≠ 0) : f.w j = 1/2 ∧ f.w k = 1 := by
  have u := f.leading_upper m
  have d : f.d.b.val (f.e j) ≤ f.d.b.val x := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr f.d.lt)).mp
    linarith
  obtain ⟨i,hi⟩ : ∃ i, f.e.repr x i ≠ 0 := by
    by_contra! z
    have hx : x = 0 := f.e.repr.injective (by ext i; simp [z])
    exact n (by simp [hx])
  have p := f.layer_mem.mp h i hi
  have high := f.fits x i hi
  have w := le_antisymm ((f.weight_mono (d.trans high)).trans p.le) (f.bounds j).1
  have s : 1/2 + f.w j + f.w k = 2 := by
    by_contra r
    exact n ((f.leading_layers h (f.in_layer rfl) (f.in_layer rfl)).trans (ite_eq_right r))
  exact ⟨w,by linarith⟩

end Frame

end QINilpotent.PaperI.Flag
