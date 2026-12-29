module

public import QINilpotent.PaperI.MarkCut.Product

/-! The differential of the quadratic correction equals the cut curvature. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {E L : Type u} {U V W Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
variable [FiniteDimensional ℝ U] (β : U →ₗ[ℝ] U →ₗ[ℝ] W)
variable {G : Type*} [Group G] {S : Action G E} [CompleteSpace E]
    [TopologicalSpace G] [IsTopologicalGroup G] [NormedAddCommGroup L]
    [NormedSpace ℝ L] {e : ExpChart G L} {P : ℕ → Space S}
variable [FiniteDimensional ℝ L] {R : Coeff e U} {M : Space S} {p : Values U E}
    {α : L →ₗ[ℝ] Values U E} (hS : S.Strong) (law : smoothLaw e)
    (h : R.rows.Closed S α) (hp : ∀ f, R.rows.Solves M α p f)
variable (sk : ∀ v w, β v w = -β w v) (t : L → Module.End ℝ W)
    (eqv : ∀ a v w, t a (β v w) = β (R.r a v) w + β v (R.r a w))

noncomputable def K (M : Space S) (p : Values U E) (α : L →ₗ[ℝ] Values U E) :
    L →ₗ[ℝ] W :=
  (1/2 : ℝ) • (pair β p).comp ((cut M).comp α)

omit [TopologicalSpace G] [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem K_apply (a : L) : K β M p α a = (1/2 : ℝ) • pair β p (cut M (α a)) := rfl

noncomputable def differential (e : ExpChart G L) (a b : L) :
    (L →ₗ[ℝ] W) →ₗ[ℝ] W where
  toFun k := t a (k b) - t b (k a) - k (e.ad a b)
  map_add' _ _ := by simp only [LinearMap.add_apply,map_add]; abel
  map_smul' _ _ := by simp only [LinearMap.smul_apply,map_smul,smul_sub,RingHom.id_apply]

include law hS h hp sk eqv in
theorem K_eq (a b : L) :
    differential t e a b (K β M p α) = pair β (cut M (α a)) (cut M (α b)) := by
  have hh := pair_product β hS law h hp a b
  rw [skew β sk (cut M (α b))] at hh
  change t a (K β M p α b) - t b (K β M p α a) - K β M p α (e.ad a b) = _
  rw [K_apply,K_apply,K_apply,map_smul,map_smul,equivariant β _ _ (eqv a),
    equivariant β _ _ (eqv b),← smul_sub,← smul_sub]
  rw [show pair β p (cut M (α (e.ad a b))) = _ from
    sub_eq_iff_eq_add.mp (eq_sub_of_add_eq hh)]
  generalize pair β (cut M (α a)) (cut M (α b)) = v
  match_scalars <;> ring

end QINilpotent.PaperI.Mark
