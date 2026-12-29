module

public import QINilpotent.PaperI.BoxSymbol.Injective

/-! Paper II's homogeneous left identities now annihilate every sufficiently long horizontal derivative of the first component. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology MeasureTheory Measure

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {I J K : Type*} (b : FiniteType.Frame I J K V Z)
namespace BoxSystem
variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]

theorem bound (n : ℕ) :
    ∃ m, ∀ (X : V →ₗ[ℝ] End ℂ M), central X n →
      ∀ F : Components V Z M, BoxSystem f F X → ∀ p, killed X m (F.u p) := by
  let b : FiniteType.Frame _ _ _ V Z :=
    ⟨finBasis ℝ V,finBasis ℝ (Dual ℝ V),finBasis ℝ (Dual ℝ Z)⟩
  obtain ⟨m,hm⟩ := left_identities n (homogeneous_rows f b) (injective f b)
  refine ⟨m,fun X step F sol => ?_⟩
  have h := (rows_iff f b X F).mp sol
  apply killed.apply b.u F.u
  intro i
  apply killed.of_basis b.v
  intro w hw
  exact hm.vanish (step.reindex b.v) (u := b.read F) h w hw.ge (.inl i)

end BoxSystem

end QINilpotent.PaperI.Geometry
