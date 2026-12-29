module

public import QINilpotent.PaperII.SymbolComplexAction.Quotient

/-! The same infinitesimal action on the horizontal space, on chains, and on homology. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {x y : L} {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}

noncomputable def actV (A : V →L[ℝ] V) := A.toLinearMap

noncomputable def diffV (G₀ : Subgroup (V ≃ₗ[ℝ] V)) : Diff G₀ actV where
  d := { toFun := actV, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  atZero X _ v := tangent_of_derivative
    ((ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp_hasDerivAt _ (flow_deriv_zero X))
  leibniz _ _ _ _ x := apply_br rfl x

noncomputable def actM (ρ : Rep G₀ M) (A : V →L[ℝ] V) := (ρ.act A).toLinearMap

noncomputable def diffM (h : ClosedGroup G₀) (ρ : Rep G₀ M) : Diff G₀ (actM ρ) where
  d := { toFun := fun X => (ρ.d X).toLinearMap
         map_add' X Y := by rw [map_add]; rfl
         map_smul' t X := by rw [map_smul]; rfl }
  atZero X _ x := tangent_of_derivative (Detection.vector_deriv ρ X x)
  leibniz X Y a b x := apply_br (ρ.d_br h a b).symm x

noncomputable def comm (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  base₂ (br (V := V))

namespace Diff

variable {u₁ : (V →L[ℝ] V) → End ℝ J} (A : Diff G₀ u₀)

noncomputable abbrev dc : Vec (V →L[ℝ] V) →ₗ[ℂ] End ℂ (Vec E) := base₂ A.d

omit [Module.Finite ℝ E] in
theorem dc_inc (X : V →L[ℝ] V) : A.dc (inc X) = base (A.d X) := base₂_inc A.d X

omit [Module.Finite ℝ E] in
theorem natural (B : Diff G₀ u₁) (h : ClosedGroup G₀) (b : E →ₗ[ℝ] J)
    (m : ∀ ⦃U⦄, U ∈ operators G₀ → ∀ u, b (u₀ U u) = u₁ U (b u))
    (p : X' ∈ (alg G₀).baseChange ℂ) (z : Vec E) : base b (A.dc X' z) = B.dc X' (base b z) := by
  refine sub_induction (motive := fun X => base b (A.dc X z) = B.dc X (base b z)) p ?_ ?_ ?_
  · intro X r
    rw [dc_inc,dc_inc]
    induction z using vec_induction with
    | real v =>
      rw [base_inc,base_inc,base_inc,base_inc]
      exact congrArg inc (((A.atZero r v).map b).same (B.atZero r _) (fun t => m (h.line r t) _))
    | add x y a b => rw [map_add,map_add,map_add,map_add,a,b]
    | mul t x a => rw [map_smul,map_smul,map_smul,map_smul,a]
  · intro X Y a b
    rw [map_add,LinearMap.add_apply,map_add,a,b,map_add,LinearMap.add_apply]
  · intro t X a
    rw [map_smul,LinearMap.smul_apply,map_smul,a,map_smul,LinearMap.smul_apply]

omit [Module.Finite ℝ E] in
theorem leibnizC (p : X' ∈ (alg G₀).baseChange ℂ) (q : Y' ∈ (alg G₀).baseChange ℂ) (z : Vec E) :
    A.dc X' (A.dc Y' z) = A.dc Y' (A.dc X' z) + A.dc (comm V X' Y') z := by
  refine sub_induction (motive := fun X => A.dc X (A.dc Y' z) =
    A.dc Y' (A.dc X z) + A.dc (comm V X Y') z) p ?_ ?_ ?_
  · intro X r
    refine sub_induction (motive := fun Y => A.dc (inc X) (A.dc Y z) =
      A.dc Y (A.dc (inc X) z) + A.dc (comm V (inc X) Y) z) q ?_ ?_ ?_
    · intro Y s
      rw [dc_inc,dc_inc,comm,base₂_inc,base_inc,dc_inc]
      induction z using vec_induction with
      | real x => simp only [base_inc,A.leibniz r s,map_add]
      | add a b p q => simp only [map_add,p,q]; rw [add_add_add_comm]
      | mul t a p => simp only [map_smul,p,smul_add]
    · intro Y Z a b
      simp only [map_add,LinearMap.add_apply,a,b]
      rw [add_add_add_comm]
    · intro t Y a
      simp only [map_smul,LinearMap.smul_apply,a,smul_add]
  · intro X Y a b
    simp only [map_add,LinearMap.add_apply,a,b]
    rw [add_add_add_comm]
  · intro t X a
    simp only [map_smul,LinearMap.smul_apply,a,smul_add]

end Diff

end SymbolComplex

end QINilpotent.PaperII
