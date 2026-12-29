module

public import QINilpotent.PaperI.MarkCut.Limit

/-! Paper I §2, co:second. The Lie map into the target modulo the third intrinsic term. -/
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
variable [FiniteDimensional ℝ W] {H : Type*} [LieRing H] [LieAlgebra ℝ H]
    (A : L →ₗ[ℝ] H) (i : W →ₗ[ℝ] H)
    (abelian : ∀ u v, ⁅i u,i v⁆ = 0)
    (action : ∀ a w, i (t a w) = ⁅A a,i w⁆)
    (mean : ∀ a b, A (e.ad a b) - ⁅A a,A b⁆ = i (pair β (α a) (α b)))

include law hS h hp sk eqv hP cen abelian action mean

theorem corrected (F : (ℕ → ℝ) →ₗ[ℝ] ℝ)
    (correct : ∀ u a, Tendsto u atTop (𝓝 a) → F u = a) :
    let k := vectorLimit F (fun j => K β (P j) (p j) α)
    let B := A + i.comp k
    ∀ a b, B (e.ad a b) = ⁅B a,B b⁆ := by
  intro k B a b
  have he := K_exact β hS law h hp sk t eqv hP cen F correct a b
  have hx := mean a b
  rw [← he] at hx
  change A (e.ad a b) - ⁅A a,A b⁆ = i (t a (k b) - t b (k a) - k (e.ad a b)) at hx
  rw [map_sub,map_sub,action,action] at hx
  change A (e.ad a b) + i (k (e.ad a b)) = ⁅A a + i (k a),A b + i (k b)⁆
  rw [add_lie,lie_add,lie_add,abelian,← lie_skew (i (k a)) (A b)]
  rw [sub_eq_iff_eq_add.mp hx]
  abel

theorem co_second (D : Submodule ℝ (ℕ → ℝ)) (F : D →ₗ[ℝ] ℝ)
    (contains : converging ≤ D)
    (correct : ∀ (u : D) (a : ℝ), Tendsto (u : ℕ → ℝ) atTop (𝓝 a) → F u = a)
    (dom : ∀ x (f : W →ₗ[ℝ] ℝ), (fun j => f (K β (P j) (p j) α x)) ∈ D) :
    let _ := ExpChart.lieRing law
    let _ := ExpChart.lieAlgebra law
    ∃ (B : L →ₗ⁅ℝ⁆ H) (k : L →ₗ[ℝ] W), (∀ x, B x = A x + i (k x)) ∧
      ∀ x (f : W →ₗ[ℝ] ℝ), f (k x) = F ⟨_,dom x f⟩ := by
  let _ := ExpChart.lieRing law
  let _ := ExpChart.lieAlgebra law
  obtain ⟨T,ht,hl⟩ := extend_limit D F contains correct
  let k := vectorLimit T (fun j => K β (P j) (p j) α)
  let B : L →ₗ⁅ℝ⁆ H := {
    A + i.comp k with
    map_lie' := fun {a b} => corrected β hS law h hp sk t eqv hP cen A i abelian action mean T hl a b }
  refine ⟨B,k,fun _ => rfl,fun x f => ?_⟩
  let m := f.comp (LinearMap.applyₗ (R := ℝ) (M₂ := W) x)
  change m k = _
  rw [← ht]
  exact vectorLimit_eval T _ m

end QINilpotent.PaperI.Mark
