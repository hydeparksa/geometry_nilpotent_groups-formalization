module

public import QINilpotent.PaperII.Path.Conclusion

/-! Paper II §11, mult:path. Starting at a multiple node,
work backwards. At every chord jump directly to the last neighbour.
The resulting induced path may stop as soon as a multiple node is
encountered. -/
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

def edge (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (α β : T →ₗ[ℝ] ℝ) :=
  α ∈ nodes G D ∧ β ∈ nodes G D ∧ α (sharp T β) < 0

def Linked (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) :=
  Relation.ReflTransGen (edge G D)

theorem one_or_many (b : β ∈ nodes G D) :
    multiplicity G β = 1 ∨ 2 ≤ multiplicity G β := by
  have t : 1 ≤ multiplicity G β := Submodule.one_le_finrank_iff.mpr b.1.2
  omega

theorem attach (c : Chamber G D) (a : α ∈ nodes G D) (l : multiplicity G α = 1)
    (r : Route G D β J η)
    (h : α ∈ J ∨ ∃ γ ∈ J, α (sharp T γ) < 0) : ∃ I ξ, Route G D α I ξ := by
  induction r with
  | @last β b p =>
    rcases h with e|⟨γ,m,z⟩
    · exact ⟨_,_,mem_singleton_iff.mp e ▸ Route.last b p⟩
    rw [mem_singleton_iff.mp m] at z
    exact ⟨_,_,(Route.last b p).prepend a l
      (fun e => distinct b.1 z (mem_singleton_iff.mp e).symm) z
      (fun _ q n => (n (mem_singleton_iff.mp q)).elim)⟩
  | @prepend β δ ξ I t b w f s j ih =>
    have r := t.prepend b w f s j
    by_cases q : α ∈ I ∨ ∃ γ ∈ I, α (sharp T γ) < 0
    · exact ih q
    push Not at q
    by_cases e : α = β
    · subst α; exact ⟨_,_,r⟩
    have z : α (sharp T β) < 0 := by
      rcases h with (k|k)|⟨γ,k|k,m⟩
      · exact (e k).elim
      · exact (q.1 k).elim
      · rwa [← k]
      · exact (m.not_ge (q.2 γ k)).elim
    refine ⟨_,_,r.prepend a l (by simp [e,q.1]) z ?_⟩
    intro γ k n
    have m := (mem_insert_iff.mp k).resolve_left n
    rw [sharp_symm]
    exact le_antisymm (Diagram.nonpos c a (t.nodes m) (fun u => q.1 (u ▸ m))) (q.2 γ m)

theorem route (c : Chamber G D) (b : β ∈ nodes G D) (p : 2 ≤ multiplicity G β)
    (h : Linked G D α β) : ∃ J η, Route G D α J η := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_,_,.last b p⟩
  | head e _ ih =>
    rcases one_or_many e.1 with l|m
    · obtain ⟨J,η,r⟩ := ih
      exact attach c e.1 l r (.inr ⟨_,r.head,e.2.2⟩)
    exact ⟨_,_,.last e.1 m⟩

end QINilpotent.PaperII.Propagation
