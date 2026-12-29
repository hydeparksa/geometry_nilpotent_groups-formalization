module

public import QINilpotent.PaperI.MarkGauge.Brackets

/-! The marking error involves only projections of the fixed gauge. In particular it tends to zero. -/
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
variable {R : Coeff e U} {p : ℕ → Values U E} {η : L →ₗ[ℝ] Values U E}
    {π : U →ₗ[ℝ] V} {u : Values V E} {z : ℕ → Values V E} {α d : L →ₗ[ℝ] Values V E}
variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    (β : U →ₗ[ℝ] U →ₗ[ℝ] W) (γ : V →ₗ[ℝ] V →ₗ[ℝ] Z) (τ : W →ₗ[ℝ] Z)
    (sk : ∀ v w, γ v w = -γ w v) (br : ∀ v w, τ (β v w) = γ (π v) (π w))
    (kill : ∀ a v, π (R.r a v) = 0)
    (hu : ∀ a f, S.HasD e a (u f) (d a f))
    (first : ∀ a, push π (η a) = α a + d a)
variable (hP : Common e P) (hp : ∀ j f, R.rows.Solves (P j) η (p j) f)
    (hz : ∀ j, Plain e (P j) α (z j)) (A B : L →ₗ[ℝ] Z)
    (second : ∀ a, A a - B a = -pair γ u (α a) - (1/2 : ℝ) • pair γ u (d a))

include sk br kill hu first hP hp hz second

theorem error (j : ℕ) (a : L) :
    A a + τ (K β (P j) (p j) η a) - marking B γ (z j) α a =
      (pair γ (cut (P j) u) (α a) - pair γ u (α a)) +
        (1/2 : ℝ) • (pair γ (cut (P j) u) (d a) - pair γ u (d a)) := by
  rw [K_apply,map_smul, two_terms β γ τ sk br kill hu first (hP.cut j) (hp j) (hz j),
    marking_apply,sub_eq_iff_eq_add.mp (second a)]
  match_scalars <;> ring

theorem compare (cen : Centred S u) (a : L) (m : Z →ₗ[ℝ] ℝ) :
    Tendsto (fun j => m (A a + τ (K β (P j) (p j) η a)) - m (marking B γ (z j) α a))
      atTop (𝓝 0) := by
  have hh (y : Values V E) :
      Tendsto (fun j => m (pair γ (cut (P j) u) y) - m (pair γ u y)) atTop (𝓝 0) := by
    simpa only [sub_self] using (limit_left γ hP cen y m).sub_const (m (pair γ u y))
  have he := (hh (α a)).add ((hh (d a)).const_smul (1/2:ℝ))
  rw [smul_zero,add_zero] at he
  simp_rw [← map_sub, error β γ τ sk br kill hu first hP hp hz A B second,map_add,
    map_smul,map_sub]
  exact he

end QINilpotent.PaperI.Mark
