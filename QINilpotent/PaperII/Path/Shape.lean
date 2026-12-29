module

public import QINilpotent.PaperII.Path.Extend

/-! The path sum is a short root orthogonal to the path
except at its first node. Its coroot takes value two there. -/
@[expose] public section
namespace QINilpotent.PaperII.Path
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Edge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}

structure Shape (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (α : T →ₗ[ℝ] ℝ)
    (J : Set (T →ₗ[ℝ] ℝ)) (η : T →ₗ[ℝ] ℝ) : Prop where
  root : η ∈ positive G D
  first : α (sharp T η) = 2 * factor η
  rest : ∀ γ ∈ J, γ ≠ α → γ (sharp T η) = 0
  longer : multiplicity G α = 1 → factor α = 2 * factor η ∧ Reduced G η

theorem Route.angle (c : Chamber G D) (t : Route G D β J η) (s : Shape G D β J η)
    (a : α ∈ Diagram.nodes G D) (l : multiplicity G α = 1) (v : α (sharp T β) < 0)
    (z : ∀ γ ∈ J, γ ≠ β → γ (sharp T α) = 0) : Angle α η ∧ Reduced G η := by
  have b := t.nodes t.head
  have e : α (sharp T η) = α (sharp T β) := by
    rw [sharp_symm α η,t.coefficient t.head z,sharp_symm]
  by_cases f : multiplicity G β = 1
  · have r := s.longer f
    exact ⟨propagate c a.1 b.1 s.root v e r.1,r.2⟩
  have q : β = η ∧ 2 ≤ multiplicity G β := by
    cases t with
    | last _ p => exact ⟨rfl,p⟩
    | prepend _ _ k => exact (f k).elim
  rw [← q.1]
  obtain ⟨w,u,r⟩ := common_edge c a b v l q.2
  exact ⟨⟨w,u⟩,r⟩

theorem Route.shape (c : Chamber G D) (p : Route G D α J η) : Shape G D α J η := by
  induction p with
  | last a l =>
    refine ⟨a.1,by unfold factor; ring,?_,fun m => ?_⟩
    · exact fun _ h n => (n (mem_singleton_iff.mp h)).elim
    omega
  | @prepend α β η J t a l f v z s =>
    obtain ⟨w,r⟩ := t.angle c s a l v z
    have na := ne_of_positive a.1
    have nr := ne_of_positive s.root
    refine ⟨w.root c a.1 s.root,w.head na nr,?_,fun _ =>
      ⟨(w.ratio na nr).trans (by rw [w.length na nr]),w.reduced c a.1 r⟩⟩
    intro γ m n
    have g : γ ∈ J := (mem_insert_iff.mp m).resolve_left n
    rw [map_add,map_add]
    by_cases h : γ = β
    · subst γ
      rw [← t.coefficient t.head z,sharp_symm η α,w.pair nr,s.first,neg_add_cancel]
    rw [z _ g h,s.rest _ g h,add_zero]

theorem Shape.value (s : Shape G D α J η) : α (coroot η) = 2 :=
  mul_right_cancel₀ (factor_pos (ne_of_positive s.root)).ne'
    ((Edge.evaluate (ne_of_positive s.root) α).symm.trans s.first)

theorem Shape.other (s : Shape G D α J η) (b : β ∈ J) (n : β ≠ α) : β (coroot η) = 0 := by
  rw [coroot,map_smul,s.rest _ b n,smul_zero]

end QINilpotent.PaperII.Path
