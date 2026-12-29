module

public import QINilpotent.PaperII.GraphLimit.Conditions

/-! Two consequences of irreducibility. A nonzero covector is
nonzero on a generic translate of any fixed vector. No nonzero
vector projects to zero on every translate of a nonzero subspace. -/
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
variable {v : R} {x y : V} {l r : V →ₗ[ℝ] ℝ}

theorem span (p : Graph.Simple J ⊤) (n : x ≠ 0) (h : ∀ A ∈ MatrixGroup.principal J, A x ∈ S) :
    S = ⊤ := by
  refine top_unique ((p.generates x Submodule.mem_top n).trans (cyclic_le ?_))
  intro A a y m
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp m
  rw [map_smul]
  exact S.smul_mem t (h A a)

theorem direction (p : Graph.Simple J ⊤) (j : ClosedGroup J) (n : x ≠ 0)
    (u : l ≠ 0) : ∀ᶠ A in generic J, l (A x) ≠ 0 := by
  obtain ⟨A,a,b⟩ : ∃ A ∈ MatrixGroup.principal J, l (A x) ≠ 0 := by
    by_contra! h
    exact u (LinearMap.ker_eq_top.mp (span (S := l.ker) p n h))
  let L := l.toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ V x)
  exact GenericFrame.nonzero j (f := L) (fun _ _ => L.analyticAt _) a b

theorem separate (p : Graph.Simple J ⊤) (j : ClosedGroup J) (n : x ≠ 0)
    (u : ¬ (l = 0 ∧ r = 0)) :
    ∀ᶠ A in generic J, ¬ (l (A x) = 0 ∧ r (A x) = 0) := by
  by_cases a : l = 0
  · exact (direction p j n (fun b => u ⟨a,b⟩)).mono fun _ m e => m e.2
  exact (direction p j n a).mono fun _ m e => m e.1

theorem transverse_inverse (a : V ≃ₗ[ℝ] V) (R : Submodule ℝ V) :
    Transverse R (operator a) ((operator a⁻¹).comp R.subtypeL) := by
  have t : axis R (operator a) ((operator a⁻¹).comp R.subtypeL) = ContinuousLinearMap.id ℝ R := by
    apply ContinuousLinearMap.ext
    intro v
    change R.orthogonalProjectionOnto ((operator a * operator a⁻¹) v.val) = v
    rw [op_inv]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _
  change Function.Bijective (axis R (operator a) _)
  rw [t]
  exact Function.bijective_id

theorem transverse_generic (j : ClosedGroup J) (a : A ∈ MatrixGroup.principal J)
    (R : Submodule ℝ V) :
    ∀ᶠ B in generic J, Transverse R A (B.comp R.subtypeL) := by
  obtain ⟨g,_,rfl⟩ := principal_sub J a
  have t := GenericFrame.injective (P := R.orthogonalProjectionOnto.comp (operator g))
    (L := R.subtypeL) j (principal_inv a) (transverse_inverse g R).1
  filter_upwards [t] with B h
  exact ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (axis R (operator g) (B.comp R.subtypeL)).toLinearMap) rfl).mp h⟩

end QINilpotent.PaperII.GraphLimit
