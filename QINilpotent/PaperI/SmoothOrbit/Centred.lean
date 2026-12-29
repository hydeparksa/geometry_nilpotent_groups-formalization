module

public import QINilpotent.PaperI.SmoothOrbit.Increment

/-! Centred velocities have centred increments. Closed velocities give the cocycle identity. -/
@[expose] public section
namespace QINilpotent.PaperI.Window
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)} {R : FourthAction S}
    {a : L} {u v : Fourth μ}
variable {α : L →ₗ[ℝ] Fourth μ}

def Reduced (S : Action G (Hilbert μ)) (α : L →ₗ[ℝ] Fourth μ) :=
  ∀ x, embed (α x) ∈ (Space.fixed S ⊤).Wᗮ

omit [IsTopologicalGroup G] in
theorem centred (R : FourthAction S) (h : Reduced S α) (g : G) :
    embed (increment R e α g) ∈ (Space.fixed S ⊤).Wᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro y hy
  let ℓ := (innerSL ℝ y).comp (embed (μ := μ))
  let x := e.exp.symm g
  have eq (s : ℝ) : ℓ (arc R e α x s) = 0 := by
    change ⟪y,embed (R.T _ (α x))⟫ = _
    rw [← R.lift,S.adj,(Space.mem_fixed _ _).mp hy _ (Subgroup.mem_top _)]
    exact (Submodule.mem_orthogonal _ _).mp (h x) y hy
  change ℓ (∫ t : ℝ in 0..1, arc R e α x t) = 0
  rw [← ℓ.intervalIntegral_comp_comm ((arc_cont _).intervalIntegrable _ _)]
  simp [eq]

variable [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
    (hS : S.Strong) (h : Scalar.Closed S e (lower α))

include C hS h in
theorem product (R : FourthAction S) (g k : G) :
    increment R e α (g*k) = increment R e α g + R.T g (increment R e α k) := by
  apply embed_injective
  rw [map_add,← R.lift,embed_increment,embed_increment,embed_increment,Scalar.cocycle C hS h]

end QINilpotent.PaperI.Window
