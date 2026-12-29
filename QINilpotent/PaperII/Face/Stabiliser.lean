module

public import QINilpotent.PaperII.Face.Top

/-! The compact stabiliser of a horizontal subspace, with the
topology induced by its operator representation. -/
@[expose] public section
namespace QINilpotent.PaperII.Face
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler Stratified Retract Detection Coercivity
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F : Submodule ℝ V} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}

noncomputable def stabiliser (G : Subgroup (V ≃ₗ[ℝ] V)) (E : Submodule ℝ V) :
    Subgroup (V ≃ₗ[ℝ] V) where
  carrier := {a | a ∈ K G ∧ operator a ∈ preserving E}
  one_mem' := ⟨(K G).one_mem,fun _ h => h⟩
  mul_mem' := fun a b => ⟨(K G).mul_mem a.1 b.1,preserves_mul a.2 b.2⟩
  inv_mem' := by
    intro a h
    refine ⟨(K G).inv_mem h.1,push_le.mp ?_⟩
    have d := push_eq (mem_operators.mpr (K_le G h.1)) h.2
    exact (show Orbit.push (operator a⁻¹) E = E by
      conv_lhs => rw [← d]
      rw [← push_mul,inv_op,push_one]).le

theorem compact_stabiliser (hg : ClosedGroup G) (E : Submodule ℝ V) :
    IsCompact (operators (stabiliser G E)) := by
  have eq : operators (stabiliser G E) =
      operators (K G) ∩ (preserving E : Set (V →L[ℝ] V)) := by
    ext A
    constructor
    · rintro ⟨a,h,rfl⟩
      exact ⟨⟨a,h.1,rfl⟩,h.2⟩
    · rintro ⟨⟨a,h,rfl⟩,m⟩
      exact ⟨a,⟨h,m⟩,rfl⟩
  rw [eq]
  exact hg.compact.inter_right (preserving E).isClosed_of_finiteDimensional

noncomputable def matrix (k : stabiliser G E) := operator k.val

theorem topology (hg : ClosedGroup G) (E : Submodule ℝ V) :
    ∃ _ : TopologicalSpace (stabiliser G E), IsTopologicalGroup (stabiliser G E) ∧
      T2Space (stabiliser G E) ∧ CompactSpace (stabiliser G E) ∧
      Continuous (matrix (G:=G) (E:=E)) := by
  let C := stabiliser G E
  let f : C → V →L[ℝ] V := matrix
  let _ : TopologicalSpace C := TopologicalSpace.induced f inferInstance
  have em : IsEmbedding f := ⟨.induced _,fun _ _ h => Subtype.ext
    (LinearEquiv.ext fun x => DFunLike.congr_fun h x)⟩
  have c := em.continuous
  refine ⟨inferInstance,{continuous_mul := ?_,continuous_inv := ?_},em.t2Space,?_,c⟩
  · apply em.toIsInducing.continuous_iff.mpr
    exact (c.comp continuous_fst).mul (c.comp continuous_snd)
  · apply em.toIsInducing.continuous_iff.mpr
    have eq : f ∘ (fun k : C => k⁻¹) = fun k => (f k)† :=
      funext fun k => k.property.1.2.symm
    rw [eq]
    exact continuous_star.comp c
  · rw [← isCompact_univ_iff,em.isCompact_iff,image_univ]
    have eq : range f = operators C := by
      ext A
      exact ⟨by rintro ⟨k,rfl⟩; exact ⟨_,k.property,rfl⟩,
        by rintro ⟨a,m,rfl⟩; exact ⟨⟨a,m⟩,rfl⟩⟩
    rw [eq]
    exact compact_stabiliser hg E

end QINilpotent.PaperII.Face
