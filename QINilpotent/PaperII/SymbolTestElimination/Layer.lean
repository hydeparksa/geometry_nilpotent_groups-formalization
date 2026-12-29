module

public import QINilpotent.PaperII.SymbolTestModule.Derived
public import QINilpotent.PaperII.SymbolTestWeight.Gauge

/-! An arbitrary homogeneous letter raises order by its Carnot degree. The
character on a bracket is zero, even though its differential need not vanish. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]
    {X : L →ₗ[ℝ] End ℂ M} {ξ : V →ₗ[ℝ] ℂ}
    {R : Type*} [AddCommMonoid R] [Module ℝ R] {U : R →ₗ[ℝ] M} {w : R →ₗ[ℝ] ℂ}

def Brackets (e : ExpChart G L) (X : L →ₗ[ℝ] End ℂ M) :=
  ∀ x y a, X (e.ad x y) a = X x (X y a) - X y (X x a)

namespace Evaluation

variable (b : Evaluation (X.comp i) U ξ w)

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem layer (H : Stratified e D i c) (hX : Brackets e X)
    (hx : x ∈ stratum e i k) {a : M} (ha : a ∈ b.order j) :
    X x a ∈ b.order (j+(k+1)) ∧ b.value (j+(k+1)) (X x a) = ξ (H.first x) * b.value j a := by
  induction k generalizing x j a with
  | zero =>
    rw [stratum] at hx
    obtain ⟨v,rfl⟩ := hx
    rw [H.first_incl]
    exact b.step ha v
  | succ k ih =>
    rw [stratum] at hx
    induction hx using Submodule.span_induction with
    | zero =>
      rw [map_zero,LinearMap.zero_apply,map_zero,map_zero,map_zero,zero_mul]
      exact ⟨Submodule.zero_mem _,rfl⟩
    | add x y _ _ u v =>
      rw [map_add,LinearMap.add_apply,map_add,map_add,map_add,add_mul,u.2,v.2]
      exact ⟨Submodule.add_mem _ u.1 v.1,rfl⟩
    | smul r x _ u =>
      rw [map_smul,LinearMap.smul_apply,LinearMap.map_smul_of_tower,map_smul,map_smul,
        smul_mul_assoc,u.2]
      exact ⟨Submodule.smul_mem _ r u.1,rfl⟩
    | mem x h =>
      obtain ⟨v,y,hy,rfl⟩ := h
      obtain ⟨p,t⟩ := ih hy ha
      obtain ⟨z,l⟩ := b.step ha v
      obtain ⟨p',t'⟩ := b.step p v
      obtain ⟨z',l'⟩ := ih hy z
      simp only [LinearMap.comp_apply] at z l p' t' z' l'
      rw [show j+1+(k+1) = j+(k+1)+1 by omega] at z' l'
      rw [hX,show j+(k+1+1) = j+(k+1)+1 by omega,H.first_ad,map_zero,zero_mul]
      refine ⟨Submodule.sub_mem _ p' z',?_⟩
      rw [map_sub,t',l',t,l]
      ring

end Evaluation

end SymbolTest

end QINilpotent.PaperII
