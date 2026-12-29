module

public import QINilpotent.PaperII.Roots.Transport

/-! The symmetric centre is a commuting space of self-adjoint operators.
Orthogonal elements normalise it, and every infinitesimal generator
preserves all its horizontal weight spaces. -/
@[expose] public section
namespace QINilpotent.PaperII.Centre
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}

structure SymmetricCentre (G : Subgroup (V ≃ₗ[ℝ] V)) (T : Submodule ℝ (V →L[ℝ] V)) : Prop where
  closed : ClosedGroup G
  polar : PolarGroup G
  eq : T = centre (alg G) ⊓ symmetric V

theorem SymmetricCentre.mem (z : SymmetricCentre G T) :
    X ∈ T ↔ (X ∈ alg G ∧ ∀ Y ∈ alg G, br X Y = 0) ∧ X† = X := by
  rw [z.eq,Submodule.mem_inf,mem_centre (closed_alg z.closed) (stable_alg z.closed z.polar)]
  rfl

theorem SymmetricCentre.commuting (z : SymmetricCentre G T) : Commuting G T :=
  ⟨fun _ h => (z.mem.mp h).1.1,fun _ h => (z.mem.mp h).2,
    fun _ _ h k => (z.mem.mp h).1.2 _ (z.mem.mp k).1.1⟩

theorem SymmetricCentre.neutral (z : SymmetricCentre G T) (h : X ∈ alg G) :
    X ∈ rootSpace G T 0 := by
  refine ⟨h,fun H => ?_⟩
  rw [LinearMap.zero_apply,zero_smul]
  exact (z.mem.mp H.property).1.2 X h

theorem SymmetricCentre.normalises (z : SymmetricCentre G T) (a : A ∈ operators (K G)) :
    Normalises G T A := by
  refine ⟨a,?_⟩
  intro X hx
  obtain ⟨⟨m,c⟩,s⟩ := z.mem.mp hx
  refine z.mem.mpr ⟨⟨rot_alg z.closed a m,?_⟩,by rw [rot_adj,s]⟩
  intro Y hy
  have eq := rot_br a X (rot (A†) Y)
  rw [cancel_rot a,c _ (rot_alg z.closed (adj_K a) hy),map_zero] at eq
  exact eq.symm

theorem trace_dual (h : Normalises G T A) (μ : T →ₗ[ℝ] ℝ) :
    sharp T (h.twist μ) = h.onT (sharp T μ) := by
  apply flat_injective
  rw [flat_sharp]
  apply LinearMap.ext
  intro H
  obtain ⟨D,rfl⟩ := h.onT.surjective H
  rw [h.twist_onT]
  exact (sharp_eq μ D).symm.trans (rot_isometry h.orthogonal _ _).symm

end QINilpotent.PaperII.Centre
