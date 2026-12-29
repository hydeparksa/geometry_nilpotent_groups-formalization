module

public import QINilpotent.PaperI.FlagLimit.Survival

/-! A trilinear test on homogeneous vectors can be reduced to three basis vectors of the same respective weights. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {ι : Type*} {t : Triple V Z}
namespace Frame
variable (f : Frame t ι)

theorem in_layer {i : ι} {r : ℚ} (e : f.w i = r) : f.e i ∈ f.layer r :=
  Submodule.subset_span ⟨i,e,rfl⟩

theorem layer_test {W : Type*} [AddCommGroup W] [Module ℝ W] (L : V →ₗ[ℝ] W)
    {r : ℚ} {x : V} (h : x ∈ f.layer r) (n : L x ≠ 0) :
    ∃ i, f.w i = r ∧ L (f.e i) ≠ 0 := by
  by_contra! a
  apply n
  suffices f.layer r ≤ L.ker from this h
  apply Submodule.span_le.mpr
  rintro _ ⟨i,m,rfl⟩
  exact a i m

theorem layer_zero {A : Trilinear V Z} {r s u : ℚ}
    (a : ∀ i j k, f.w i = r → f.w j = s → f.w k = u → A (f.e i) (f.e j) (f.e k) = 0)
    {x y z : V} (hx : x ∈ f.layer r) (hy : y ∈ f.layer s) (hz : z ∈ f.layer u) :
    A x y z = 0 := by
  by_contra n
  obtain ⟨i,p,b⟩ := f.layer_test ((A.flip y).flip z) hx n
  obtain ⟨j,q,c⟩ := f.layer_test ((A (f.e i)).flip z) hy b
  obtain ⟨k,d,m⟩ := f.layer_test (A (f.e i) (f.e j)) hz c
  exact m (a _ _ _ p q d)

theorem above_two {r s u : ℚ} {x y z : V} (hx : x ∈ f.layer r) (hy : y ∈ f.layer s)
    (hz : z ∈ f.layer u) (h : 2 < r + s + u) : t.T x y z = 0 := by
  refine f.layer_zero ?_ hx hy hz
  rintro i j k rfl rfl rfl
  by_contra n
  exact h.not_ge (f.upper n)

theorem leading_layers {r s u : ℚ} {x y z : V} (hx : x ∈ f.layer r) (hy : y ∈ f.layer s)
    (hz : z ∈ f.layer u) : f.leading.T x y z =
      if r+s+u = 2 then t.T x y z else 0 := by
  split
  next h =>
    apply sub_eq_zero.mp
    refine f.layer_zero (A := f.leading.T - t.T) ?_ hx hy hz
    rintro i j k rfl rfl rfl
    simp [leading_basis,h]
  next h =>
    refine f.layer_zero ?_ hx hy hz
    rintro i j k rfl rfl rfl
    simp [leading_basis,h]

end Frame

end QINilpotent.PaperI.Flag
