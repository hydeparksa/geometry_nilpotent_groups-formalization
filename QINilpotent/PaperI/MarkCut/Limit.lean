module

public import QINilpotent.PaperI.MarkCut.Correction

/-! All scalar limits come from a single linear extension. The correcting sequence itself need not converge. -/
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
variable [FiniteDimensional ℝ L] {R : Coeff e U} {p : ℕ → Values U E}
    {α : L →ₗ[ℝ] Values U E} (hS : S.Strong) (law : smoothLaw e)
    (h : R.rows.Closed S α) (hp : ∀ j f, R.rows.Solves (P j) α (p j) f)
variable (sk : ∀ v w, β v w = -β w v) (t : L → Module.End ℝ W)
    (eqv : ∀ a v w, t a (β v w) = β (R.r a v) w + β v (R.r a w))
variable (hP : Common e P) (cen : ∀ a, Centred S (α a))

include law h hP in
theorem primitives :
    ∃! q : ℕ → Values U E, ∀ j f, R.rows.Solves (P j) α (q j) f := by
  have he (j : ℕ) := Cuts.Rows.solve law (hP.cut j) h
  choose q hq using fun j => (he j).exists
  exact ⟨q,hq,fun r hr => funext fun j => (he j).unique (hr j) (hq j)⟩

include law hS h hp sk eqv hP cen in
theorem K_limit (a b : L) (m : W →ₗ[ℝ] ℝ) :
    Tendsto (fun j => m (differential t e a b (K β (P j) (p j) α))) atTop
      (𝓝 (m (pair β (α a) (α b)))) := by
  simp_rw [fun j => K_eq β hS law h (hp j) sk t eqv a b]
  exact limit_both β hP (cen a) (cen b) m

variable [FiniteDimensional ℝ W]
    (F : (ℕ → ℝ) →ₗ[ℝ] ℝ) (correct : ∀ u a, Tendsto u atTop (𝓝 a) → F u = a)

include law hS h hp sk eqv hP cen correct in
theorem K_exact (a b : L) :
    differential t e a b (vectorLimit F (fun j => K β (P j) (p j) α)) =
      pair β (α a) (α b) :=
  limit_equation F correct _ _ _ (K_limit β hS law h hp sk t eqv hP cen a b)

end QINilpotent.PaperI.Mark
