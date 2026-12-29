module

public import QINilpotent.PaperII.SerreImage.Pieces

/-! If a one-dimensional root space survives, so does every source mapping non-trivially to it. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open LieAlgebra.SemiDirectSum

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {A : Datum (Option ι)}
    {x y : L} {F : ι → LieDerivation K L L} {b c : ℤ} {i j : ι}
    {d : Option ι → ℤ} {p : Positive K A}
    {g : Option ι → ℤ}
namespace Placement
variable [DecidableEq ι] (t : Placement A x F)
include t
variable [Fintype ι] [CharZero K]

omit t in
theorem inject_generator (m : p ∈ slice K A d) (v : p ≠ 0) (k : 0 < d none)
    (w : mark A (some i) d < 0) : ⁅gen K A (some i),p⁆ ≠ 0 := by
  let s := (through K A (i := some i) (d := d) ⟨none,by simp,k⟩).reverse
  have b : p ∈ s.P 0 := by
    change p ∈ slice K A (d + (-0:ℤ) • unit (some i))
    rwa [neg_zero,zero_smul,add_zero]
  intro z
  apply v
  apply s.zero_of_power b (n := 1)
  · change (1:ℤ) ≤ -mark A (some i) d + 2*0
    omega
  rw [pow_one]
  exact z

omit [Fintype ι] [CharZero K] in
theorem project_old (i : ι) (m : p ∈ slice K A d) (k : 0 < d none) :
    t.project ⁅gen K A (some i),p⁆ = F i (t.project p) := by
  change projl _ (t.hom ⁅gen K A (some i),p⁆) = _
  rw [LieHom.map_lie,t.simple,t.lifted (layer_le k (slice_layer m rfl)),right_left,projl_inl_apply]
  rfl

omit t [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem on_line {U B : Type*} [AddCommGroup U] [Module K U] [AddCommGroup B] [Module K B]
    (f : U →ₗ[K] B)
    {N : Submodule K U} {u : U} (h : N.map f ≠ ⊥) (v : finrank K N = 1)
    (l : u ∈ N) (n : u ≠ 0) : f u ≠ 0 := by
  have : FiniteDimensional K N := FiniteDimensional.of_finrank_pos (v.symm ▸ zero_lt_one)
  have r : K ∙ u = N := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr l) (by rw [v,finrank_span_singleton n])
  intro z
  apply h
  rw [← r,Submodule.map_span,Set.image_singleton,z,Submodule.span_singleton_eq_bot.mpr rfl]

theorem backward (s : Symmetriser A) (v : t.piece g ≠ ⊥) (w : 0 < s.sq g)
    (e : g = d + unit (some i)) (k : 0 < d none) (m : mark A (some i) d < 0)
    (h : slice K A d ≠ ⊥) : t.piece d ≠ ⊥ := by
  obtain ⟨q,a,b⟩ := (Submodule.ne_bot_iff _).mp h
  have n := inject_generator a b k m
  have l : ⁅gen K A (some i),q⁆ ∈ slice K A g := by rw [e]; exact raise_mem _ a
  have z := t.occurs v
  have dim := (s.real z w).dimension K (piece_nonneg z)
  have f := on_line t.project v dim l n
  rw [t.project_old _ a k] at f
  intro u
  have r : t.project q ∈ t.piece d := ⟨q,a,rfl⟩
  rw [u] at r
  exact f (by rw [show t.project q = 0 from r,map_zero])

end Placement

end QINilpotent.PaperII.Serre
