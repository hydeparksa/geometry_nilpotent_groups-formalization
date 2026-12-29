module

public import QINilpotent.PaperII.OrthogonalAdjoint.Lorentz

/-! The Lorentz adjoint module is real irreducible, including in dimension four. In a proper ideal every coordinate null line would be stable. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {I : Type*} [DecidableEq I] [Fintype I] {t i j k : I}
    {s : Signs ℝ I} {X Y : Matrix I I ℝ} {a u v : I → ℝ} {r : ℝ}
    {N : Submodule ℝ (Matrix I I ℝ)}
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Lorentz
variable (h : Lorentz s t) (st : s.Stable N)
include h st

theorem transverse (q : ¬ s.skews ≤ N) (m : X ∈ s.skews) (n : X ∈ N)
    (b : i ≠ t) (c : j ≠ t) (e : j ≠ i) (p : r*r = 1) :
    X j t + r * X j i = 0 := by
  by_contra v
  have z : (X *ᵥ ray t i r) j ≠ 0 := by
    simpa [ray,Matrix.mulVec_add,Matrix.mulVec_smul] using v
  have g := h.positive b p c e (s.skew_orthogonal m _) z
  have f := s.detect st m n (h.null b p) g.ne' (Pi.single i 1)
  rw [ray,s.add_wedge,s.smul_wedge,s.wedge_self,smul_zero,add_zero,s.wedge_unit,
    N.smul_mem_iff (left_ne_zero_of_mul_eq_one (s.sq t))] at f
  exact q (s.one_rotation st b f)

theorem adjoint (d : 3 ≤ Fintype.card I) (l : N ≤ s.skews) (p : N ≠ ⊥) : s.skews ≤ N := by
  by_contra q
  obtain ⟨X,n,v⟩ := (Submodule.ne_bot_iff _).mp p
  have m := l n
  have f (i j : I) (b : i ≠ t) (c : j ≠ t) (e : j ≠ i) : X j t = 0 ∧ X j i = 0 := by
    have a := h.transverse st q m n b c e (r := 1) (by norm_num)
    have g := h.transverse st q m n b c e (r := -1) (by norm_num)
    constructor <;> linarith
  have g (j : I) (c : j ≠ t) : X j t = 0 := by
    obtain ⟨i,e,b⟩ := third c d
    exact (f i j b.symm c e).1
  apply v
  ext j i
  by_cases a : j = i
  · rw [a]; exact s.skew_diag m _
  by_cases b : i = t
  · subst i; exact g j a
  by_cases c : j = t
  · subst j
    rw [s.skew_entry m,g _ b,mul_zero,neg_zero]; rfl
  exact (f i j b c a).2

end Lorentz

end QINilpotent.PaperII.OrthogonalModel
