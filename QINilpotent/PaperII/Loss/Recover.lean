module

public import QINilpotent.PaperII.Loss.Graph

/-! Recover the parameters by induction on height. The inverse
on the image extends to a polynomial on all graph matrices. -/
@[expose] public section
namespace QINilpotent.PaperII.Loss
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
    {W : Type*} [AddCommGroup W] [Module ℝ W] {j l z : W} {π : (T →ₗ[ℝ] ℝ) →ₗ[ℝ] W}
variable {d : System G T W}

theorem System.by_height (d : System G T W) {P : d.indices → Prop}
    (step : ∀ a : d.indices, (∀ b : d.indices, d.height b.val < d.height a.val → P b) → P a) :
    ∀ a, P a := by
  intro t
  by_contra h
  obtain ⟨a,n,m⟩ := (Set.toFinite {b | ¬ P b}).exists_minimalFor
    (fun b => d.height b.val) _ ⟨t,h⟩
  apply n (step a ?_)
  intro b g
  exact of_not_not fun k => g.not_ge (m k g.le)

theorem System.inverse_row (d : System G T W) (a : d.indices) :
    ∃ f : (V →L[ℝ] V) → d.part a.val, PolynomialMap f ∧ ∀ v, f (d.graph v) = v a := by
  classical
  induction a using d.by_height with
  | step a ih =>
    have t (b : d.indices) : ∃ f : (V →L[ℝ] V) → d.part b.val, PolynomialMap f ∧
        (d.height b.val < d.height a.val → ∀ v, f (d.graph v) = v b) := by
      by_cases q : d.height b.val < d.height a.val
      · obtain ⟨f,m,k⟩ := ih b q
        exact ⟨f,m,fun _ => k⟩
      exact ⟨fun _ => 0,.const _,fun l => (q l).elim⟩
    choose f m k using t
    let B : (V →L[ℝ] V) → d.Parameters := fun A b => f b A
    have pb : PolynomialMap B := .pi m
    obtain ⟨L,l⟩ := (d.restrict a).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (d.injective a))
    have p := PolynomialMap.linear (LinearMap.mulLeft ℝ (d.row a.val).starProjection)
    refine ⟨_,(p.sub ((d.remainder_polynomial a).comp pb)).map L,fun v => ?_⟩
    change L ((d.row a.val).starProjection * d.graph v - d.remainder a (B (d.graph v))) = v a
    have e : d.remainder a (B (d.graph v)) = d.remainder a v :=
      d.remainder_agree a (fun b h => k b h v)
    rw [d.triangular,e,add_sub_cancel_right]
    exact LinearMap.congr_fun l (v a)

theorem System.inverse (d : System G T W) :
    ∃ f : (V →L[ℝ] V) → d.Parameters, PolynomialMap f ∧ Function.LeftInverse f d.graph := by
  choose f m k using d.inverse_row
  exact ⟨fun A a => f a A,.pi m,fun v => funext fun a => k a v⟩

theorem System.unique (d : System G T W) : Function.Injective d.graph := by
  obtain ⟨_,_,p⟩ := d.inverse
  exact p.injective

end QINilpotent.PaperII.Loss
