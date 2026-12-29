module

public import QINilpotent.PaperI.MarkPair.Orthogonal

/-! Strong convergence in each row suffices for every scalar test of the bracket expectation. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology
open scoped RealInnerProductSpace

universe u
variable {E L : Type u} {U V W Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
variable [FiniteDimensional ℝ U] (β : U →ₗ[ℝ] U →ₗ[ℝ] W)
variable {G : Type*} [Group G] {S : Action G E} [CompleteSpace E]
    [TopologicalSpace G] [IsTopologicalGroup G] [NormedAddCommGroup L]
    [NormedSpace ℝ L] {e : ExpChart G L} {P : ℕ → Space S}

omit [CompleteSpace E] in
theorem pair_limit {p q : ℕ → Values U E} {x y : Values U E}
    (hp : ∀ f, Tendsto (fun j => p j f) atTop (𝓝 (x f)))
    (hq : ∀ f, Tendsto (fun j => q j f) atTop (𝓝 (y f))) (m : W →ₗ[ℝ] ℝ) :
    Tendsto (fun j => m (pair β (p j) (q j))) atTop (𝓝 (m (pair β x y))) := by
  simp only [pair_formula,map_sum,map_smul,smul_eq_mul]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
    ((hp _).inner (𝕜 := ℝ) (hq _)).mul_const _

theorem limit_left (h : Common e P) {x : Values U E} (hx : Centred S x)
    (y : Values U E) (m : W →ₗ[ℝ] ℝ) :
    Tendsto (fun j => m (pair β (cut (P j) x) y)) atTop (𝓝 (m (pair β x y))) :=
  pair_limit β (p := fun j => cut (P j) x) (q := fun _ => y)
    (fun f => h.centred (hx f)) (fun _ => tendsto_const_nhds) m

theorem limit_both (h : Common e P) {x y : Values U E} (hx : Centred S x)
    (hy : Centred S y) (m : W →ₗ[ℝ] ℝ) :
    Tendsto (fun j => m (pair β (cut (P j) x) (cut (P j) y))) atTop (𝓝 (m (pair β x y))) :=
  pair_limit β (p := fun j => cut (P j) x) (q := fun j => cut (P j) y)
    (fun f => h.centred (hx f)) (fun f => h.centred (hy f)) m

omit [CompleteSpace E] [IsTopologicalGroup G] in
theorem ibp {a : L} {p q dp dq : Values U E}
    (hp : ∀ f, S.HasD e a (p f) (dp f)) (hq : ∀ f, S.HasD e a (q f) (dq f)) :
    pair β dp q = -pair β p dq := by
  simp only [pair_formula,fun i j => (hp i).skew (hq j), neg_smul, Finset.sum_neg_distrib]

end QINilpotent.PaperI.Mark
