module

public import QINilpotent.PaperII.SymbolTestComplex.Bundle

/-! A complex-linear functional on complexified real covectors is evaluation on a pair of real vectors. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]

noncomputable def complexRow : Dual ℝ M →ₗ[ℝ] (M →ₗ[ℝ] ℂ) where
  toFun r := Complex.ofRealCLM.toLinearMap.comp r
  map_add' r s := LinearMap.ext fun x => Complex.ofReal_add (r x) (s x)
  map_smul' t r := LinearMap.ext fun x => by
    change ((t * r x : ℝ) : ℂ) = t • ((r x : ℝ) : ℂ)
    rw [Complex.ofReal_mul,Complex.real_smul]

theorem complex_evaluation (l : Dual ℂ (M →ₗ[ℝ] ℂ)) :
    ∃ x y, ∀ w, l w = w x + Complex.I * w y := by
  let b := (l.restrictScalars ℝ).comp (complexRow (M := M))
  obtain ⟨x,hx⟩ := (Module.evalEquiv ℝ M).surjective (Complex.reLm.comp b)
  obtain ⟨y,hy⟩ := (Module.evalEquiv ℝ M).surjective (Complex.imLm.comp b)
  have e (r : Dual ℝ M) : l (complexRow r) = complexRow r x + Complex.I * complexRow r y := by
    have s : r x = (l (complexRow r)).re := LinearMap.congr_fun hx r
    have t : r y = (l (complexRow r)).im := LinearMap.congr_fun hy r
    change l (complexRow r) = (r x:ℂ) + Complex.I * (r y:ℂ)
    rw [s,t,mul_comm,Complex.re_add_im]
  refine ⟨x,y,fun w => ?_⟩
  let a := Complex.reLm.comp w
  let c := Complex.imLm.comp w
  have p : w = complexRow a + Complex.I • complexRow c := by
    apply LinearMap.ext
    intro v
    change w v = ((w v).re:ℂ) + Complex.I * ((w v).im:ℂ)
    rw [mul_comm,Complex.re_add_im]
  rw [p,map_add,map_smul,e,e]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem member {S : Submodule ℂ (M →ₗ[ℝ] ℂ)} {b : M →ₗ[ℝ] ℂ}
    (h : ∀ x y, (∀ w ∈ S, w x + Complex.I * w y = 0) → b x + Complex.I * b y = 0) :
    b ∈ S := by
  by_contra v
  obtain ⟨l,t⟩ := Projective.exists_dual_eq_one ℂ (mt (Submodule.Quotient.mk_eq_zero S).mp v)
  obtain ⟨x,y,d⟩ := complex_evaluation (l.comp S.mkQ)
  have p : (l.comp S.mkQ) b = 0 := by
    rw [d]
    refine h x y fun w m => ?_
    rw [← d,LinearMap.comp_apply,Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero S).mpr m,map_zero]
  exact one_ne_zero (t.symm.trans p)

end SymbolTest

end QINilpotent.PaperII
