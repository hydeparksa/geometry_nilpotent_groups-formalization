module

public import QINilpotent.PaperII.Propagation.Connection

/-! One proper active wall makes every other active wall
proper, since its lowering produces a weight outside that wall.
For the path argument it therefore suffices to retain the suffix
beginning at the last active node. -/
@[expose] public section
namespace QINilpotent.PaperII.Propagation
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Edge QINilpotent.PaperII.Path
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

theorem proper (p : Generated G D μ) (a : α ∈ nodes G D) (v : α ∈ active G D μ)
    (j : J ⊆ nodes G D) (h : α ∉ J) : piece μ J ≠ ⊤ := by
  obtain ⟨H,d⟩ := outside p.toChamber j
  obtain ⟨x,m,n⟩ := mem_weights.mp p.highest.occurs
  obtain ⟨X,l,k⟩ := mem_adjointWeights.mp a.1.2
  have t := p.move p.highest v l k m n
  intro e
  have y : X x ∈ piece μ J := e.symm ▸ (Submodule.mem_top : X x ∈ (⊤ : Submodule ℝ V))
  have g : μ + -α ∉ weights μ J := by
    intro w
    have u := loss_vanish d.vanish w.2
    rw [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.neg_apply,d.unit α a h] at u
    linarith
  exact t (inner_self_eq_zero.mp ((off_face p.torus.toCommuting g (root_shift l m)) _ y))

theorem all_proper (p : Generated G D μ) (a : α ∈ nodes G D) (v : α ∈ active G D μ)
    (q : piece μ {α} ≠ ⊤) (b : β ∈ nodes G D) : piece μ {β} ≠ ⊤ := by
  by_cases e : α = β
  · rwa [← e]
  exact proper p a v (singleton_subset_iff.mpr b) e

theorem suffix (c : Chamber G D) (p : Route G D α J η) (h : Strings.Reduced G α)
    (a : ∃ γ ∈ J, γ ∈ active G D μ) :
    ∃ β ∈ active G D μ, Strings.Reduced G β ∧
      ∃ I ξ, Route G D β I ξ ∧ ∀ γ ∈ I, γ ∈ active G D μ → γ = β := by
  induction p with
  | @last β b l =>
    obtain ⟨γ,m,v⟩ := a
    rw [mem_singleton_iff.mp m] at v
    exact ⟨β,v,h,_,_,.last b l,fun _ n _ => mem_singleton_iff.mp n⟩
  | @prepend β δ ξ I t b w f s j ih =>
    by_cases q : ∃ γ ∈ I, γ ∈ active G D μ
    · have r := t.nodes t.head
      apply ih _ q
      rcases one_or_many r with l|m
      · exact line_reduced c r.1 l
      exact (common_edge c b r s w m).2.2
    obtain ⟨γ,m,v⟩ := a
    have e := (mem_insert_iff.mp m).resolve_right (fun k => q ⟨_,k,v⟩)
    rw [e] at v
    exact ⟨β,v,h,_,_,t.prepend b w f s j,
      fun γ m u => (mem_insert_iff.mp m).resolve_right (fun i => q ⟨γ,i,u⟩)⟩

end QINilpotent.PaperII.Propagation
