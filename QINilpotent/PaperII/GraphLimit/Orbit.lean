module

public import QINilpotent.PaperII.GraphLimit.Leaves

/-! Use only the distinguished orbit. Once a block preserves the
orbit of its representative it preserves the orbit of each translate,
by normality of the identity component. -/
@[expose] public section
namespace QINilpotent.PaperII.GraphLimit
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open GenericFrame OrbitForms WeakMinor FormSpan
open MatrixGroup Variation Adapted Orbit
open MeasureTheory.Measure (IsHaarMeasure)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {A B C : V →L[ℝ] V} {a : V ≃ₗ[ℝ] V}
    {R S U : Submodule ℝ V} {D : R →L[ℝ] S} {X : Submodule ℝ (R →L[ℝ] S)}

def Charts (J : Subgroup (V ≃ₗ[ℝ] V)) (X : Submodule ℝ (R →L[ℝ] S)) : Prop :=
  ∀ A ∈ MatrixGroup.principal J, Transverse R A R.subtypeL →
    ∃ D ∈ X, Lies D A R.subtypeL

theorem same (h : R ∈ orbit J U) (t : S ∈ orbit J U) : S ∈ orbit J R := by
  obtain ⟨A,m,rfl⟩ := h
  obtain ⟨a,_,rfl⟩ := principal_sub J m
  obtain ⟨B,n,rfl⟩ := t
  refine ⟨_,principal_mul n (principal_inv m),?_⟩
  dsimp only
  rw [← push_mul,mul_assoc,inv_op,mul_one]

theorem translate (h : a ∈ J) (t : push (operator a) R ∈ orbit J R)
    (b : B ∈ MatrixGroup.principal J) :
    push (operator a * B) R ∈ orbit J R := by
  obtain ⟨K,q,w⟩ := t
  refine ⟨_,principal_mul (principal_conjugate h b) q,?_⟩
  dsimp only at w ⊢
  rw [push_mul,w,← push_mul,mul_assoc (operator a * B),inv_op,mul_one]

theorem Charts.name_mem (t : Charts J X) (h : push A R ∈ orbit J R)
    (c : C ∈ MatrixGroup.principal J) (q : Transverse R C (A.comp R.subtypeL)) :
    name R S C (A.comp R.subtypeL) ∈ X := by
  obtain ⟨B,b,e⟩ := h
  dsimp only at e
  have v (x : R) : ∃ y : R, B y.val = A x.val := by
    obtain ⟨y,m,r⟩ := show A x.val ∈ push B R by rw [e]; exact ⟨_,x.property,rfl⟩
    exact ⟨⟨y,m⟩,r⟩
  have s : Function.Surjective (axis R (C * B) R.subtypeL) := by
    intro w
    obtain ⟨x,rfl⟩ := q.2 w
    obtain ⟨y,r⟩ := v x
    exact ⟨y,congrArg (fun z => R.orthogonalProjectionOnto (C z)) r⟩
  obtain ⟨D,m,r⟩ := t _ (principal_mul c b) ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (axis R (C * B) R.subtypeL).toLinearMap) rfl).mpr s,s⟩
  suffices z : Lies D C (A.comp R.subtypeL) from (Lies.unique q z).symm ▸ m
  intro x
  obtain ⟨y,w⟩ := v x
  change S.orthogonalProjectionOnto (C (A x.val)) = D (R.orthogonalProjectionOnto (C (A x.val)))
  rw [← w]
  exact r y

end QINilpotent.PaperII.GraphLimit
