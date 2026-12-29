module

public import QINilpotent.PaperI.EstimateIdeal.Noetherian

/-! Set the distinguished letters equal to zero at a character. This is
precisely the obstruction to finite dimension after quotienting by the
images of their Lie ideal. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set PaperII


open PaperII.FiniteType

variable {ι κ M : Type*} [AddCommGroup M] [Module ℂ M]
    {X : ι → End ℂ M} {P : Set ι} {n : ℕ}

/-- Restricted hypothesis of le:monic. -/
def Restricted (P : Set ι) (S : Set (Row ι κ)) : Prop :=
  ∀ χ : ι → ℂ, χ ≠ 0 → (∀ j ∈ P, χ j = 0) →
    ∀ x : κ → ℂ, (∀ r ∈ S, symbol χ x r = 0) → x = 0

def RestrictedEigen (P : Set ι) (X : ι → End ℂ M) : Prop :=
  ∀ χ : ι → ℂ, ∀ f : Dual ℂ M, f ≠ 0 →
    (∀ i x, f (X i x) = χ i * f x) → (∀ j ∈ P, χ j = 0) → ∀ i, χ i = 0

theorem Restricted.eigen {S : Set (Row ι κ)} (test : Restricted P S)
    {N : Submodule ℂ (Row ι κ)} (s : Stable prepend N) (kill : S ⊆ N) :
    RestrictedEigen P s.quotient := by
  intro χ f ne eig hz
  by_cases hc : χ = 0
  · exact fun i => by rw [hc]; rfl
  let a := fun j => f (N.mkQ (term [] j))
  have agree (x : Row ι κ) : f (N.mkQ x) = symbol χ a x := by
    induction x using row_induction with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | mul z w j =>
      rw [map_smul,map_smul,map_smul]
      congr 1
      induction w with
      | nil => rw [symbol_term,List.map_nil,List.prod_nil,one_mul]
      | cons i w ih => rw [← prepend_term,← s.on_mk,eig,ih,symbol_prepend]
  have zero := test χ hc hz a (by
    intro x hx
    have eq : N.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero N).mpr (kill hx)
    rw [← agree,eq,map_zero])
  exfalso
  apply ne
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := N.mkQ_surjective y
  rw [agree,zero,LinearMap.zero_apply]
  induction x using row_induction with
  | zero => rw [map_zero]
  | add x y hx hy => rw [map_add,hx,hy,zero_add]
  | mul z w j => rw [map_smul,symbol_term,Pi.zero_apply,mul_zero,smul_zero]

theorem marked_stable (X : ι → End ℂ M) (P : Set ι) :
    Stable X (images (marked X P)) := by
  intro i
  suffices inc : images (marked X P) ≤ (images (marked X P)).comap (X i) from fun _ hx => inc hx
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨w,j⟩,x,rfl⟩
  have a := mem_images (marked X P) (i::w,j) x
  have b := mem_images (marked X P) (w,j) (X i x)
  change X i (marked X P (w,j) x) - marked X P (w,j) (X i x) ∈ _ at a
  have h := (images (marked X P)).add_mem a b
  rw [sub_add_cancel] at h
  exact h

theorem through_quotient {N : Submodule ℂ M} (h : Stable X N) (step : central X n) :
    central h.quotient n := by
  intro i w
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := N.mkQ_surjective y
  change (h.quotient i * nested h.quotient n w) _ =
    (nested h.quotient n w * h.quotient i) _
  rw [mul_apply_eq_comp,mul_apply_eq_comp,nested_quotient,h.on_mk,h.on_mk,nested_quotient,
    ← mul_apply_eq_comp,(step i w).eq,mul_apply_eq_comp]

theorem RestrictedEigen.quotient (h : RestrictedEigen P X) :
    onlyZero (marked_stable X P).quotient := by
  let N := images (marked X P)
  intro χ f ne eig
  have nz : f.comp N.mkQ ≠ 0 := by
    intro eq
    apply ne
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := N.mkQ_surjective y
    exact LinearMap.congr_fun eq x
  apply h χ (f.comp N.mkQ) nz (fun i x => eig i (N.mkQ x))
  intro j hj
  obtain ⟨x,hx⟩ : ∃ x, f (N.mkQ x) ≠ 0 := by
    by_contra! h
    exact nz (LinearMap.ext h)
  have zero : N.mkQ (X j x) = 0 :=
    (Submodule.Quotient.mk_eq_zero N).mpr (mem_images (marked X P) ([],⟨j,hj⟩) x)
  have he : f (N.mkQ (X j x)) = χ j * f (N.mkQ x) := eig j (N.mkQ x)
  rw [zero,map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right hx

end QINilpotent.PaperI.Estimates
