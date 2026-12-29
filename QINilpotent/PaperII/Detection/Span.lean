module

public import QINilpotent.PaperII.Detection.Witness

/-! The compact orbit spans an invariant subspace for the entire
representation. Invariance passes to the differential and its adjoint. -/
@[expose] public section
namespace QINilpotent.PaperII.Detection
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G H : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {ρ : Rep G W} {v w : W} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ}
    {u z : W}
    {ℓ : Dual ℝ W} {L : Submodule ℝ W} {S : W →L[ℝ] W}

noncomputable def orbitSpan (ρ : Rep G W) (v : W) :=
  Submodule.span ℝ (compactOrbit ρ G v)

theorem mem_orbitSpan (ρ : Rep G W) (v : W) : v ∈ orbitSpan ρ v :=
  Submodule.subset_span (mem_orbit ρ v G)

theorem Witness.norm (h : Witness ρ H v ℓ) (m : w ∈ compactOrbit ρ G v) :
    ‖w‖ = 1 := by
  obtain ⟨k,hk,rfl⟩ := m
  exact (ρ.norm hk v).trans h.unit

theorem Witness.image (h : Witness ρ H v ℓ) (m : w ∈ compactOrbit ρ G v)
    (a : A ∈ operators G) : ∃ z ∈ compactOrbit ρ G v, ρ.act A w = ‖ρ.act A w‖ • z := by
  obtain ⟨k,hk,rfl⟩ := m
  obtain ⟨l,hl,e⟩ := h.projective (operators_mul a (mem_K.mp hk).1)
  rw [ρ.product a (mem_K.mp hk).1] at e
  exact ⟨_,⟨_,hl,rfl⟩,e⟩

theorem Witness.invariant (h : Witness ρ H v ℓ) : Invariant ρ (orbitSpan ρ v) := by
  intro A a
  change orbitSpan ρ v ≤ (orbitSpan ρ v).comap (ρ.act A).toLinearMap
  apply Submodule.span_le.mpr
  intro w m
  obtain ⟨z,n,e⟩ := h.image m a
  change ρ.act A w ∈ orbitSpan ρ v
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span n)

theorem invariant_derivative (h : Invariant ρ L) (hg : ClosedGroup G) (x : X ∈ alg G) :
    ρ.d X ∈ preserving L :=
  fun w m => deriv_mem (vector_deriv ρ X w) (.of_forall fun s => h (hg.line x s) _ m)

theorem kills_span (h : ∀ w ∈ compactOrbit ρ G v, S w = 0) : orbitSpan ρ v ≤ S.ker :=
  Submodule.span_le.mpr (fun _ m => h _ m)

end QINilpotent.PaperII.Detection
