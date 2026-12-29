module

public import QINilpotent.PaperII.SymbolComplexVector.Maps
public import QINilpotent.PaperII.SymbolTestModule.Basis

/-! Homogeneous characteristic equations in complex coordinates. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest FiniteType
open scoped TensorProduct

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]
    {I J : Type*} {n : ℕ} {D : E →ₗ[ℝ] End ℂ M} {U : F →ₗ[ℝ] M}
    {ξ : Dual ℂ (Vec E)} {w : Dual ℂ (Vec F)} (f : Basis I ℂ (Vec E)) (g : Basis J ℂ (Vec F))

def CharC (D : E →ₗ[ℝ] End ℂ M) (U : F →ₗ[ℝ] M)
    (ξ : Dual ℂ (Vec E)) (w : Dual ℂ (Vec F)) :=
  Character D U (row ξ) (row w)

theorem sample_of_real {χ : Dual ℂ M}
    (h : ∀ l : List E, l.length = n → ∀ z, χ (word D l (U z)) = (l.map (row ξ)).prod * row w z)
    (v : List I) (hv : v.length = n) (j : J) :
    χ (word (fun i => extC D (f i)) v (extC U (g j))) = (v.map (ξ ∘ f)).prod * w (g j) := by
  induction v generalizing n χ w with
  | nil =>
    subst n
    have d : χ.comp (extC U) = w := by
      apply base_ext
      intro z
      rw [LinearMap.comp_apply,extC_inc]
      simpa [word,row_apply] using! h [] rfl z
    simpa [word] using LinearMap.congr_fun d (g j)
  | cons i v ih =>
    subst n
    let a := word (fun i => extC D (f i)) v (extC U (g j))
    let l := χ.comp ((LinearMap.applyₗ (R := ℂ) a).comp (extC D))
    let r := (LinearMap.mulRight ℂ ((v.map (ξ ∘ f)).prod * w (g j))).comp ξ
    have d : l = r := by
      apply base_ext
      intro x
      have t := ih (χ := χ.comp (D x)) (w := (ξ (inc x)) • w) (n := v.length) (by
        intro u hu z
        specialize h (x::u) (by simp [hu]) z
        rw [word_cons,mul_apply_eq_comp,List.map_cons,List.prod_cons] at h
        rw [LinearMap.comp_apply,h,row_apply,row_apply,row_apply,LinearMap.smul_apply,smul_eq_mul]
        ring) rfl
      change χ (extC D (inc x) a) = ξ (inc x) * ((v.map (ξ ∘ f)).prod * w (g j))
      rw [extC_inc,← LinearMap.comp_apply]
      exact t.trans (by rw [LinearMap.smul_apply,smul_eq_mul]; ring)
    rw [word_cons,mul_apply_eq_comp,List.map_cons,List.prod_cons,mul_assoc]
    exact LinearMap.congr_fun d (f i)

theorem real_of_sample {χ : Dual ℂ M}
    (h : ∀ v : List I, v.length = n → ∀ j,
      χ (word (fun i => extC D (f i)) v (extC U (g j))) = (v.map (ξ ∘ f)).prod * w (g j))
    (l : List E) (hl : l.length = n) (z : F) :
    χ (word D l (U z)) = (l.map (row ξ)).prod * row w z := by
  induction l generalizing n χ w with
  | nil =>
    subst n
    have d : χ.comp (extC U) = w := by
      apply g.ext
      intro j
      simpa [word] using h [] rfl j
    simpa [word,row_apply,extC_inc] using! LinearMap.congr_fun d (inc z)
  | cons x l ih =>
    subst n
    let a := word D l (U z)
    let p := χ.comp ((LinearMap.applyₗ (R := ℂ) a).comp (extC D))
    let r := (LinearMap.mulRight ℂ ((l.map (row ξ)).prod * row w z)).comp ξ
    have d : p = r := by
      apply f.ext
      intro i
      have t := ih (χ := χ.comp (extC D (f i))) (w := (ξ (f i)) • w) (n := l.length) (by
        intro u hu j
        specialize h (i::u) (by simp [hu]) j
        rw [word_cons,mul_apply_eq_comp,List.map_cons,List.prod_cons,Function.comp_apply] at h
        rw [LinearMap.comp_apply,h,LinearMap.smul_apply,smul_eq_mul]
        ring) rfl
      exact t.trans (by
        change _ = ξ (f i) * ((l.map (row ξ)).prod * row w z)
        rw [row_apply,row_apply,LinearMap.smul_apply,smul_eq_mul]
        ring)
    rw [word_cons,mul_apply_eq_comp,List.map_cons,List.prod_cons,mul_assoc,← extC_inc D x]
    exact LinearMap.congr_fun d (inc x)

end SymbolComplex

end QINilpotent.PaperII
