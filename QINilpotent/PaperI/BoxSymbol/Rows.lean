module

public import QINilpotent.PaperI.BoxSymbol.Vanish

/-! The two additional types of row are homogeneous of degrees two and three respectively. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology MeasureTheory Measure

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {I J K : Type*} (b : FiniteType.Frame I J K V Z)
namespace BoxSystem

def rows : Set (FiniteType.Frame.Rows I J K) :=
  {r | r ∈ b.equations f.leading ∨
    (∃ p : Dual ℝ V, b.unknowns.u (p - p.comp (clean f)) = r) ∨
    ∃ k ∈ f.layer (1/2), ∃ p : Dual ℝ V, b.D k (b.unknowns.u (p.comp (piece f 1))) = r}

theorem homogeneous_rows : homogeneous FiniteType.Frame.degree (rows f b) := by
  rintro r (h|⟨p,rfl⟩|⟨k,_,p,rfl⟩)
  · exact b.homogeneous_equations f.leading _ h
  · exact ⟨2,b.pure_u _⟩
  · exact ⟨3,b.pure_D (b.pure_u _) k⟩

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]
    (X : V →ₗ[ℝ] End ℂ M) (F : Components V Z M)

theorem rows_iff : BoxSystem f F X ↔ ∀ r ∈ rows f b, b.act X F r = 0 := by
  constructor
  · rintro sol r (h|⟨p,rfl⟩|⟨k,hk,p,rfl⟩)
    · exact (b.solves_iff X F _).mp sol.contact _ h
    · rw [b.act_u,sol.projected]
    · rw [b.act_D,b.act_u,sol.half k hk]
  · intro h
    refine ⟨(b.solves_iff X F _).mpr (fun r hr => h r (Or.inl hr)),?_,?_⟩
    · intro p
      rw [← b.act_u]
      exact h _ (Or.inr (Or.inl ⟨p,rfl⟩))
    · intro k hk p
      rw [← b.act_u,← b.act_D]
      exact h _ (Or.inr (Or.inr ⟨k,hk,p,rfl⟩))

end BoxSystem

end QINilpotent.PaperI.Geometry
