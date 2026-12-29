module

public import QINilpotent.PaperII.SymbolComplexChain.CapDegree

/-! Differentiate scalar components on auxiliary spaces without choosing coordinates for their norms. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest
open scoped TensorProduct

variable {E F J : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    [AddCommMonoid J] [Module ℝ J]
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]

def Tangent (p : ℝ → E) (x : E) :=
  ∀ l : E →ₗ[ℝ] ℂ, HasDerivAt (fun t => l (p t)) (l x) 0

variable {p r : ℝ → E} {s : ℝ → F} {x y : E} {z : F}

theorem Tangent.map (a : Tangent p x) (f : E →ₗ[ℝ] F) :
    Tangent (fun t => f (p t)) (f x) := fun l => a (l.comp f)

theorem Tangent.unique [Module.Finite ℝ E] (a : Tangent p x) (b : Tangent p y) : x = y := by
  let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  apply (Module.evalEquiv ℝ E).injective
  apply LinearMap.ext
  intro l
  exact Complex.ofReal_injective
    ((a (Complex.ofRealCLM.toLinearMap.comp l)).unique (b (Complex.ofRealCLM.toLinearMap.comp l)))

theorem Tangent.same [Module.Finite ℝ E] (a : Tangent p x) (b : Tangent r y)
    (e : ∀ t, p t = r t) : x = y := a.unique ((funext e).symm ▸ b)

theorem Tangent.bilin [Module.Finite ℝ E] (a : Tangent p x) (b : Tangent s z)
    (f : E →ₗ[ℝ] F →ₗ[ℝ] J) :
    Tangent (fun t => f (p t) (s t)) (f x (s 0) + f (p 0) z) := by
  let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  intro l
  let e := Module.finBasis ℝ E
  let m := fun j => l.comp (f (e j))
  have u (v : E) (w : F) :
      l (f v w) = ∑ j, (e.coord j v : ℂ) * m j w := by
    calc
      l (f v w) = l (f (∑ j, (e.repr v) j • e j) w) := by rw [e.sum_repr]
      _ = _ := by
        rw [map_sum,LinearMap.sum_apply,map_sum]
        simp only [map_smul,LinearMap.smul_apply,Complex.real_smul]
        rfl
  rw [map_add,u,u,← Finset.sum_add_distrib]
  simp_rw [u]
  exact HasDerivAt.fun_sum fun j _ =>
    (a (Complex.ofRealCLM.toLinearMap.comp (e.coord j))).fun_mul (b (m j))

theorem tangent_of_derivative {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [FiniteDimensional ℝ K] {p : ℝ → K} {x : K} (t : HasDerivAt p x 0) : Tangent p x :=
  fun l => l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ t

theorem Tangent.stationary [Module.Finite ℝ E] (a : Tangent p x) (J : Submodule ℝ E)
    (h : ∀ t, p t ∈ J) : x ∈ J := by
  let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  have b := a.map J.mkQ
  have z (t : ℝ) : J.mkQ (p t) = 0 := (Submodule.Quotient.mk_eq_zero J).mpr (h t)
  simp_rw [z] at b
  have d : Tangent (fun _ => (0 : E ⧸ J)) 0 := by
    intro l
    simp only [map_zero]
    exact hasDerivAt_const _ _
  exact (Submodule.Quotient.mk_eq_zero J).mp (b.unique d)

end SymbolComplex

end QINilpotent.PaperII
