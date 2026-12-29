module

public import QINilpotent.PaperI.MarkGauge.First

/-! Integration by parts gives two identical mixed terms without estimating the primitive. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {E L : Type u} {U V W Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
variable {G : Type*} [Group G] {S : Action G E} [CompleteSpace E]
    [TopologicalSpace G] [IsTopologicalGroup G] [NormedAddCommGroup L]
    [NormedSpace ℝ L] {e : ExpChart G L} {P : ℕ → Space S}
variable {R : Coeff e U} {M : Space S} {p : Values U E} {η : L →ₗ[ℝ] Values U E}
    {π : U →ₗ[ℝ] V} {u z : Values V E} {α d : L →ₗ[ℝ] Values V E}
variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    (β : U →ₗ[ℝ] U →ₗ[ℝ] W) (γ : V →ₗ[ℝ] V →ₗ[ℝ] Z) (τ : W →ₗ[ℝ] Z)
    (sk : ∀ v w, γ v w = -γ w v) (br : ∀ v w, τ (β v w) = γ (π v) (π w))
    (kill : ∀ a v, π (R.r a v) = 0)
    (hu : ∀ a f, S.HasD e a (u f) (d a f))
    (first : ∀ a, push π (η a) = α a + d a)

include hu sk in
omit [IsTopologicalGroup G] in
theorem mixed (hz : Plain e M α z) (a : L) :
    pair γ z (d a) = pair γ (cut M u) (α a) := by
  have he := ibp γ (p := z) (q := u) (dp := cut M (α a)) (dq := d a)
    (fun f => (hz f).2 a) (hu a)
  rw [skew γ sk _ u,cut_transfer,neg_inj] at he
  exact he.symm

include br kill hu sk first in
theorem two_terms (hm : Admissible e M) (hp : ∀ f, R.rows.Solves M η p f)
    (hz : Plain e M α z) (a : L) :
    τ (pair β p (cut M (η a))) =
      pair γ z (α a) + pair γ (cut M u) (α a) + pair γ (cut M u) (α a) +
        pair γ (cut M u) (d a) := by
  rw [cut_remove β (cut_eq (fun f => (hp f).1)),natural β γ π τ br,
    first_primitive hm hp kill hu first hz,first, map_add (pair γ),LinearMap.add_apply,
    map_add,map_add,mixed γ sk hu hz]
  abel

noncomputable def marking (B : L →ₗ[ℝ] Z) (γ : V →ₗ[ℝ] V →ₗ[ℝ] Z)
    (z : Values V E) (α : L →ₗ[ℝ] Values V E) : L →ₗ[ℝ] Z :=
  B + (1/2 : ℝ) • (pair γ z).comp α

omit [CompleteSpace E] in
theorem marking_apply (B : L →ₗ[ℝ] Z) (a : L) :
    marking B γ z α a = B a + (1/2 : ℝ) • pair γ z (α a) := rfl

end QINilpotent.PaperI.Mark
