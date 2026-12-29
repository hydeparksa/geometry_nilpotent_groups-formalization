module

public import QINilpotent.PaperI.ScaleLayers.Picard

/-! Polynomial extension of the rescaled group law across inverse scale zero. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable [FiniteDimensional ℝ L]

theorem prod_exists : ∃ f : Args L → L, PolynomialMap f ∧ ∀ t : ℝ, t ≠ 0 → ∀ x y : L,
    f (t,P.dil t x,P.dil t y) = P.dil t (e.product (x,y)) := by
  obtain ⟨f,hf,err⟩ := P.picard c
  refine ⟨fun p => f (p,1), hf.comp (PolynomialMap.identity.pair (.const 1)),fun t ht x y => ?_⟩
  have hh := err t ht x y 1
  change _ ∈ (intrinsic C).stage c at hh
  rwa [(intrinsic C).stop,Submodule.mem_bot,one_smul,sub_eq_zero] at hh

noncomputable def prod (t : ℝ) (x y : L) : L := P.prod_exists.choose (t,x,y)

theorem polynomial : PolynomialMap (fun p : Args L => P.prod p.1 p.2.1 p.2.2) :=
  P.prod_exists.choose_spec.1

theorem poly_prod {U : Type*} [AddCommGroup U] [Module ℝ U] {x y : U → L} {t : U → ℝ}
    (ht : PolynomialMap t) (hx : PolynomialMap x) (hy : PolynomialMap y) :
    PolynomialMap (fun u => P.prod (t u) (x u) (y u)) :=
  P.polynomial.comp (ht.pair (hx.pair hy))

theorem prod_scale {t : ℝ} (ht : t ≠ 0) (x y : L) :
    P.prod t (P.dil t x) (P.dil t y) = P.dil t (e.product (x,y)) :=
  P.prod_exists.choose_spec.2 t ht x y

theorem prod_inv {t : ℝ} (ht : t ≠ 0) (x y : L) :
    P.prod t x y = P.dil t (e.product (P.dil t⁻¹ x,P.dil t⁻¹ y)) := by
  rw [← P.prod_scale ht,P.cancel ht,P.cancel ht]

theorem cont_prod (x y : L) : Continuous (fun t => P.prod t x y) :=
  (P.poly_prod PolynomialMap.identity (.const x) (.const y)).continuous

end Split

end QINilpotent.PaperI.Scaling
