module

public import QINilpotent.PaperII.SymbolTestModule.Limits

/-! Passage from a finite frame to arbitrary ordered derivatives. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open FiniteType

variable {V C M : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommMonoid C] [Module ℝ C] [AddCommGroup M] [Module ℂ M]
    [Module ℝ M] [IsScalarTower ℝ ℂ M]
    {X : V →ₗ[ℝ] End ℂ M} {u : C →ₗ[ℝ] M}
    {ξ : V →ₗ[ℝ] ℂ} {w : C →ₗ[ℝ] ℂ}

variable {ι κ : Type*} (e : Basis ι ℝ V) (b : Basis κ ℝ C)
    {n : ℕ} {χ : Dual ℂ M}

theorem symbol_basis
    (h : ∀ l : List ι, l.length = n → ∀ j,
      χ (word (fun i => X (e i)) l (u (b j))) = (l.map (ξ ∘ e)).prod * w (b j))
    (v : List V) (hv : v.length = n) (z : C) :
    χ (word X v (u z)) = (v.map ξ).prod * w z := by
  induction v generalizing n χ w with
  | nil =>
    subst n
    have d : (χ.restrictScalars ℝ).comp u = w := by
      apply b.ext
      intro j
      exact (show χ (u (b j)) = w (b j) by simpa [word] using h [] rfl j)
    simpa [word] using LinearMap.congr_fun d z
  | cons x v ih =>
    subst n
    let a := word X v (u z)
    let f := (χ.restrictScalars ℝ).comp
      (((LinearMap.applyₗ (R := ℂ) a).restrictScalars ℝ).comp X)
    let g := (LinearMap.mulRight ℝ ((v.map ξ).prod * w z)).comp ξ
    have d : f = g := by
      apply e.ext
      intro i
      have t := ih (χ := χ.comp (X (e i))) (w := (ξ (e i)) • w)
        (n := v.length) (by
          intro l hl j
          specialize h (i::l) (by simp [hl]) j
          rw [word_cons,mul_apply_eq_comp,List.map_cons,List.prod_cons,Function.comp_apply] at h
          rw [LinearMap.comp_apply,h,LinearMap.smul_apply,smul_eq_mul]
          ring) rfl
      change χ (X (e i) (word X v (u z))) = ξ (e i) * ((v.map ξ).prod * w z)
      rw [← LinearMap.comp_apply,t,LinearMap.smul_apply,smul_eq_mul]
      ring
    rw [word_cons,mul_apply_eq_comp,List.map_cons,List.prod_cons,mul_assoc]
    exact LinearMap.congr_fun d x

theorem killed_basis
    (h : ∀ j, killed (fun i => X (e i)) n (u (b j))) (z : C) : killed X n (u z) := by
  intro l hl
  by_contra v
  obtain ⟨χ,q⟩ := Projective.exists_dual_ne_zero ℂ v
  apply q
  have a := symbol_basis (X := X) (u := u) (ξ := 0) (w := 0) (χ := χ) e b
    (n := n) (fun v hv j => by rw [h j v hv,map_zero,LinearMap.zero_apply,mul_zero]) l hl z
  simpa only [LinearMap.zero_apply,mul_zero] using a

end SymbolTest

end QINilpotent.PaperII
