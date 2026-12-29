module

public import QINilpotent.PaperII.DoublePath.Maximum

/-! The common kernel of the simple raising operators is killed by the whole raising algebra. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering WallSpectrum
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}
    {ι κ : Type*} {j l k₀ : ι}
    [FiniteDimensional ℝ U] {ρ : Rep M U}

def annihilator (ρ : Rep M U) (u : U) : Submodule ℝ (V →L[ℝ] V) where
  carrier := {X | X ∈ alg M ∧ ρ.d (X†) u = 0}
  zero_mem' := ⟨Submodule.zero_mem _,by rw [map_zero,map_zero]; rfl⟩
  add_mem' h k := ⟨Submodule.add_mem _ h.1 k.1,by
    rw [map_add,map_add,add_apply,h.2,k.2,add_zero]⟩
  smul_mem' r _ h := ⟨Submodule.smul_mem _ r h.1,by rw [adj_smul,map_smul,smul_apply,h.2,smul_zero]⟩

theorem annihilator_closed (c : Chamber M D) (ρ : Rep M U) (u : U) :
    BracketClosed (annihilator ρ u) := by
  intro X Y h k
  refine ⟨c.closed.bracket h.1 k.1,?_⟩
  rw [br_adj,Rep.d_br _ c.closed (adj_alg c.closed c.polar k.1) (adj_alg c.closed c.polar h.1),br_eq]
  change ρ.d (Y†) (ρ.d (X†) u) - ρ.d (X†) (ρ.d (Y†) u) = _
  rw [h.2,k.2,map_zero,map_zero,sub_zero]

theorem simple_raising (c : Chamber M D)
    (base : ∀ α ∈ nodes M D, ∀ X ∈ rootSpace M T (-α), ρ.d (X†) u = 0)
    (a : β ∈ positive M D) (h : X ∈ rootSpace M T β) : ρ.d X u = 0 := by
  have v := generate_root c (annihilator_closed c ρ u)
    (fun α m X h => ⟨h.1,base α m X h⟩) a (c.torus.adj_root c.closed c.polar h)
  simpa only [ContinuousLinearMap.adjoint_adjoint] using v.2

end QINilpotent.PaperII.Higher
