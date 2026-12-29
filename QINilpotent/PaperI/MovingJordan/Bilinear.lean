module

public import QINilpotent.PaperI.MovingJordan.Transfer

/-! Jordan decomposition for a bilinear law. The two inputs and the output act by commuting operators on the space of laws. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving.Jordan
open Module Set
open Algebra Polynomial

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A B S T : Module.End ℝ E}

noncomputable abbrev Bilin (E : Type*) [AddCommGroup E] [Module ℝ E] :=
  E →ₗ[ℝ] E →ₗ[ℝ] E

noncomputable def inputs (A : Module.End ℝ E) : Module.End ℝ (Bilin E) :=
  pre (Module.End ℝ E) A * post E (pre E A)

noncomputable def output (A : Module.End ℝ E) : Module.End ℝ (Bilin E) :=
  post E (post E A)

theorem coordinates (A B : Module.End ℝ E) : Commute (inputs A) (output B) :=
  (commute _ _).mul_left (post_comm E (commute _ _))

theorem Part.respects [FiniteDimensional ℝ E] (a : Part A S) (β : Bilin E)
    (h : ∀ x y, β (A x) (A y) = A (β x y)) (x y : E) :
    β (S x) (S y) = S (β x y) := by
  have i : Part (inputs A) (inputs S) := (a.precomp (Module.End ℝ E)).mul
    ((a.precomp E).postcomp E) (commute _ _) (commute _ _) (commute _ _) (commute _ _)
  have o : Part (output A) (output S) := (a.postcomp E).postcomp E
  have c := i.sub o (coordinates _ _) (coordinates _ _) (coordinates _ _) (coordinates _ _)
  have he : (inputs A - output A) β = 0 :=
    sub_eq_zero.mpr (LinearMap.ext fun u => LinearMap.ext (h u))
  exact LinearMap.congr_fun (LinearMap.congr_fun (sub_eq_zero.mp (c.zero_on β he)) x) y

theorem Part.injective (h : Part A S) (ha : Function.Injective A) : Function.Injective S := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have eq (n : ℕ) : ((A-S)^n) x = (A^n) x := by
    induction n with
    | zero => rw [pow_zero,pow_zero]
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,LinearMap.sub_apply,
        show S ((A^n) x) = (A^n) (S x) from LinearMap.congr_fun (h.comm.symm.pow_right n).eq x,
        hx,map_zero,sub_zero,pow_succ',mul_apply_eq_comp]
  obtain ⟨n,hn⟩ := h.nil
  have inj (n : ℕ) : Function.Injective (A^n) := by
    induction n with
    | zero => rw [pow_zero]; exact Function.injective_id
    | succ n ih => rw [pow_succ']; exact ha.comp ih
  apply inj n
  rw [← eq,hn,LinearMap.zero_apply,map_zero]

end QINilpotent.PaperI.Moving.Jordan
