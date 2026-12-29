module

public import QINilpotent.PaperI.LiftGraph.Second

/-! The covariant derivative and the weak equation tested on a graph. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} {c : ℕ} (C : CentralFiltration e c)
variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    (A : L →ₗ[ℝ] H) {p : Values H E} {d : L →ₗ[ℝ] Values H E}

def Derivative (S : Action G E) (e : ExpChart G L) (p : Values H E)
    (d : L →ₗ[ℝ] Values H E) := ∀ a f, S.HasD e a (p f) (d a f)

noncomputable def cov (A : L →ₗ[ℝ] H) (p : Values H E)
    (d : L →ₗ[ℝ] Values H E) : L →ₗ[ℝ] Values H E where
  toFun a := d a + push (bracket H (A a)) p
  map_add' a b := by
    apply LinearMap.ext
    intro f
    simp [push_apply,LinearMap.comp_add]
    abel
  map_smul' t a := by
    apply LinearMap.ext
    intro f
    simp [push_apply,smul_add,LinearMap.comp_smul]

omit [FiniteDimensional ℝ H] in
theorem cov_apply (a : L) : cov A p d a = d a + push (bracket H (A a)) p := rfl

def Equation (S : Action G E) (e : ExpChart G L) (A : L →ₗ[ℝ] H)
    (v : L →ₗ[ℝ] Values H E) (a b : L) (t : Values H E) :=
  ∀ f u, S.Smooth e u →
    ⟪v a f,S.D e b u⟫ - ⟪v b f,S.D e a u⟫ =
      ⟪twistDefect (e := e) A v a b f - t f,u⟫

variable [FiniteDimensional ℝ L] [CompleteSpace E] {a b : L} {v : L →ₗ[ℝ] Values H E}
    {t : Values H E} (hS : S.Strong) (law : smoothLaw e)

omit [FiniteDimensional ℝ H] in
theorem Derivative.test (hS : S.Strong) (law : smoothLaw e) (hp : Derivative S e p d)
    (hv : Equation S e A v a b t) (f g : Dual ℝ H) :
    ⟪d b f,v a g⟫ - ⟪d a f,v b g⟫ =
      ⟪p f,(twistDefect (e := e) A v a b - t) g⟫ := by
  have hh : S.Graph e (p f) (d.flip f) := fun x => hp x f
  rw [real_inner_comm _ (d b f),real_inner_comm _ (d a f),real_inner_comm _ (p f)]
  exact hh.two hS law b a _ _ _ (hv g)

theorem Derivative.contract (hS : S.Strong) (law : smoothLaw e) (hp : Derivative S e p d)
    (hv : Equation S e A v a b t) :
    pair (bracket H) (d b) (v a) - pair (bracket H) (d a) (v b) =
      pair (bracket H) p (twistDefect (e := e) A v a b - t) := by
  simp only [pair_formula,← Finset.sum_sub_distrib,← sub_smul,hp.test A hS law hv]

end QINilpotent.PaperI.Mark
