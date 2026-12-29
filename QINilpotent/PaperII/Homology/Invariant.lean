module

public import QINilpotent.PaperII.Homology.Spaces

/-! Invariant subspaces and compression. Transpose stability turns
an invariant quotient into an invariant subspace. -/
@[expose] public section
namespace QINilpotent.PaperII.Homology
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Cartan
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G H : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}

def Invariant (ρ : Rep G W) (E : Submodule ℝ W) : Prop :=
  ∀ ⦃A⦄, A ∈ operators G → ρ.act A ∈ preserving E

variable {ρ : Rep G W} {E F : Submodule ℝ W}

theorem Invariant.inf (e : Invariant ρ E) (f : Invariant ρ F) : Invariant ρ (E ⊓ F) :=
  fun _ m x h => ⟨e m x h.1,f m x h.2⟩

theorem Invariant.orthogonal (e : Invariant ρ E) (p : PolarGroup G) : Invariant ρ Eᗮ := by
  intro A a x h
  apply (Submodule.mem_orthogonal E _).mpr
  intro y u
  rw [← ContinuousLinearMap.adjoint_inner_left,← ρ.adj]
  exact (Submodule.mem_orthogonal E _).mp h _ (e (adj_mem p a) _ u)

noncomputable def Invariant.rep (e : Invariant ρ E) : Rep G E where
  act A := compress E E (ρ.act A)
  smooth := by
    apply smooth_operators
    intro x
    exact E.orthogonalProjectionOnto.contDiff.comp (ρ.smooth.clm_apply (contDiff_const (c := x.val)))
  one := by rw [ρ.one,compress_one]
  mul := fun _ _ a b => by rw [ρ.mul a b,compress_mul _ (e b)]
  adj A := by rw [ρ.adj,compress_adj]

theorem Invariant.act (e : Invariant ρ E) (a : A ∈ operators G) (v : E) :
    (e.rep.act A v).val = ρ.act A v.val := compress_value (e a) v

theorem Invariant.projection (e : Invariant ρ E) (p : PolarGroup G) (a : A ∈ operators G)
    (v : W) : ρ.act A (E.orthogonalProjectionOnto v) =
      (E.orthogonalProjectionOnto (ρ.act A v)).val := by
  have q : ρ.act A (E.orthogonalProjectionOnto v) ∈ E :=
    e a _ (E.orthogonalProjectionOnto v).property
  have d := e.orthogonal p a _ (E.sub_starProjection_mem_orthogonal v)
  rw [map_sub] at d
  have h := (Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr d)
  rw [map_sub,sub_eq_zero] at h
  exact congrArg Subtype.val
    ((Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨_,q⟩ : E)).symm.trans h.symm)

end QINilpotent.PaperII.Homology
