module

public import QINilpotent.PaperII.Strings.Cartan
public import QINilpotent.PaperII.Span.Bounds

/-! Simple roots, descent in the chamber and absence of
a difference root. -/
@[expose] public section
namespace QINilpotent.PaperII.Diagram
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}

def nodes (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) :=
  {α ∈ positive G D | ∀ β ∈ positive G D, ∀ γ ∈ positive G D, β + γ ≠ α}

theorem finite_nodes (c : Chamber G D) : (nodes G D).Finite :=
  c.finite.subset fun _ m => m.1

theorem descent (c : Chamber G D) {P : (T →ₗ[ℝ] ℝ) → Prop}
    (step : ∀ α ∈ positive G D, (∀ β ∈ positive G D, β D < α D → P β) → P α)
    (a : α ∈ positive G D) : P α := by
  by_contra z
  let S := {β ∈ positive G D | ¬ P β}
  have fin : S.Finite := c.finite.subset fun _ h => h.1
  obtain ⟨β,b,m⟩ := fin.exists_minimalFor (fun γ => γ D) _ ⟨α,a,z⟩
  apply b.2 (step β b.1 ?_)
  intro γ g l
  exact of_not_not fun h => l.not_ge (m ⟨g,h⟩ l.le)

theorem by_sums (c : Chamber G D) {P : (T →ₗ[ℝ] ℝ) → Prop}
    (base : ∀ α ∈ nodes G D, P α)
    (add : ∀ β γ, P β → P γ → P (β + γ)) (a : α ∈ positive G D) : P α := by
  apply descent c _ a
  intro δ d ih
  by_cases n : ∀ β ∈ positive G D, ∀ γ ∈ positive G D, β + γ ≠ δ
  · exact base _ ⟨d,n⟩
  push Not at n
  obtain ⟨β,b,γ,g,rfl⟩ := n
  exact add _ _ (ih _ b (by rw [LinearMap.add_apply]; exact lt_add_of_pos_right _ g.1))
    (ih _ g (by rw [LinearMap.add_apply]; exact lt_add_of_pos_left _ b.1))

theorem no_difference (c : Chamber G D) (a : α ∈ nodes G D) (b : β ∈ nodes G D)
    (n : α ≠ β) (m : X ∈ rootSpace G T (α - β)) : X = 0 := by
  by_contra k
  rcases (c.regular.nonzero (sub_ne_zero.mpr n) m k).lt_or_gt with l|l
  · have g : β - α ∈ positive G D := by
      rw [← neg_sub]
      exact ⟨by rw [LinearMap.neg_apply]; exact neg_pos.mpr l,
        mem_adjointWeights.mpr ⟨X,by rwa [neg_neg],k⟩⟩
    exact b.2 α a.1 _ g (add_sub_cancel _ _)
  have g : α - β ∈ positive G D := ⟨l,mem_adjointWeights.mpr
    ⟨_,c.torus.adj_root c.closed c.polar m,fun e =>
      k (ContinuousLinearMap.adjoint.injective (e.trans (map_zero _).symm))⟩⟩
  exact a.2 β b.1 _ g (add_sub_cancel _ _)

end QINilpotent.PaperII.Diagram
