module

public import QINilpotent.PaperII.Parabolic.Activity

/-! Build an induced path backwards from its last node.
The indices record the first node, the set of nodes and their sum. -/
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

inductive Route (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) :
    (T →ₗ[ℝ] ℝ) → Set (T →ₗ[ℝ] ℝ) → (T →ₗ[ℝ] ℝ) → Prop
  | last {α : T →ₗ[ℝ] ℝ} (node : α ∈ nodes G D) (large : 2 ≤ multiplicity G α) :
      Route G D α {α} α
  | prepend {α β η : T →ₗ[ℝ] ℝ} {J : Set (T →ₗ[ℝ] ℝ)}
      (tail : Route G D β J η) (node : α ∈ nodes G D) (line : multiplicity G α = 1)
      (fresh : α ∉ J) (next : α (sharp T β) < 0)
      (rest : ∀ γ ∈ J, γ ≠ β → γ (sharp T α) = 0) : Route G D α (insert α J) (α+η)

theorem Route.nodes (p : Route G D α J η) : J ⊆ Diagram.nodes G D := by
  induction p with
  | last n _ => exact singleton_subset_iff.mpr n
  | prepend _ n _ _ _ _ ih => exact insert_subset n ih

theorem Route.head (p : Route G D α J η) : α ∈ J := by
  cases p with
  | last => exact mem_singleton _
  | prepend => exact mem_insert _ _

theorem Route.loss (p : Route G D α J η) : η ∈ AddSubmonoid.closure J := by
  induction p with
  | last => exact AddSubmonoid.subset_closure (mem_singleton _)
  | prepend _ _ _ _ _ _ ih =>
    exact add_mem (AddSubmonoid.subset_closure (mem_insert _ _))
      (AddSubmonoid.closure_mono (subset_insert _ _) ih)

theorem Route.coefficient (p : Route G D α J η) (m : δ ∈ J)
    (z : ∀ γ ∈ J, γ ≠ δ → γ H = 0) : η H = δ H := by
  induction p with
  | last => rw [mem_singleton_iff.mp m]
  | @prepend β γ ξ I t n l f _ _ ih =>
    rw [LinearMap.add_apply]
    rcases m with e|b
    · subst δ
      rw [loss_vanish (fun x hx => z x (mem_insert_of_mem _ hx)
        (fun h => f (h ▸ hx))) t.loss,add_zero]
    have d : β ≠ δ := fun e => f (e.symm ▸ b)
    rw [z β (mem_insert _ _) d,zero_add]
    exact ih b (fun x hx => z x (mem_insert_of_mem _ hx))

end QINilpotent.PaperII.Path
