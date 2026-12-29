module

public import QINilpotent.PaperII.Face.Perturb

/-! The exposed-face test in supporting-hyperplane form.
Pass first to the smallest admissible subface, then to the leading
component of the class supplied by the Euler test. -/
@[expose] public section
namespace QINilpotent.PaperII.Face
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler Stratified Retract Detection Coercivity
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {E F : Submodule ℝ V} {P Q X : V →L[ℝ] V} {B : L →L[ℝ] L}
    {T : Submodule ℝ (V →L[ℝ] V)} {Y Z : T} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}
    {M : Subgroup (V ≃ₗ[ℝ] V)} {α β μ ν : T →ₗ[ℝ] ℝ}

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem noncommuting_subspace (a : E ≤ F) (h : Noncommuting e (i.comp F.subtype)) :
    Noncommuting e (i.comp E.subtype) := by
  intro x y g
  let f := Submodule.inclusion a
  apply h (f x) (f y)
  rw [linearIndependent_fin2] at g ⊢
  have b : Function.Injective f := Submodule.inclusion_injective a
  change f y ≠ 0 ∧ ∀ r : ℝ, r • f y ≠ f x
  exact ⟨(map_ne_zero_iff f b).mpr g.1,fun r h => g.2 r (b ((map_smul f r y).trans h))⟩

theorem class_test (p : PolarGroup (fullGroup H.horizontal))
    (t : Torus (fullGroup H.horizontal) T) (f : Exposes Y r S) (a : Smallest S)
    (v : LeafClass H (fullGroup H.horizontal) (faceSpace S))
    (z : Z.val ∈ derived (alg (fullGroup H.horizontal))) (g : ∀ μ ∈ S, 0 < μ Z) :
    positiveTest H (fullGroup H.horizontal) := by
  have hg := closed_full H
  obtain ⟨n,j,x,m⟩ := v.witness (exposed_split f t)
  obtain ⟨W,ng,ip,fd,σ,q,h⟩ := words_exist e i c
  have c := carried p h le_rfl m
  obtain ⟨Y₁,d,k⟩ := perturb t hg Y
  obtain ⟨ν,w,l⟩ := leading_exists (representation p h n j) t hg c.live Y₁
  have val := leading_value t f c l
  have o := interior_weight p h t f a l.eigen l.ne (weight_two m) val
  have r := leading_ray t hg p (.self _) f k c l
  have w := leading_nonnegative t hg c l (protects _ f val o)
  exact ray_test p (.self _) (tested p h n j) t d r w ⟨Z,z,o.positive a.nonempty g⟩

theorem minimal_test (p : PolarGroup (fullGroup H.horizontal))
    (t : Torus (fullGroup H.horizontal) T) (f : Exposes Y r S) (a : Smallest S)
    (b : Noncommuting e (i.comp (faceSpace S).subtype))
    (z : Z.val ∈ derived (alg (fullGroup H.horizontal))) (g : ∀ μ ∈ S, 0 < μ Z) :
    positiveTest H (fullGroup H.horizontal) :=
  class_test p t f a (leaf_euler H (closed_full H) le_rfl a.large b) z g

theorem exposed_test (p : PolarGroup (fullGroup H.horizontal))
    (t : Torus (fullGroup H.horizontal) T) (f : Exposes Y r S)
    (d : 2 ≤ finrank ℝ (faceSpace S)) (b : Noncommuting e (i.comp (faceSpace S).subtype))
    (z : Z.val ∈ derived (alg (fullGroup H.horizontal))) (g : ∀ μ ∈ S, 0 < μ Z) :
    positiveTest H (fullGroup H.horizontal) := by
  obtain ⟨R,a,m,Y₀,s,h⟩ := shrink t f d
  exact minimal_test p t h m (noncommuting_subspace (face_mono a) b) z (fun μ l => g μ (a l))

open MeasureTheory Measure Energy

variable [MeasurableSpace G] [BorelSpace G] (vol : Measure G) [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
include vol

theorem exposed_affinity (p : PolarGroup (fullGroup H.horizontal))
    (hi : Adapted.Irreducible (fullGroup H.horizontal))
    (nz : ∃ x y z, H.tensor.T x y z ≠ 0)
    (t : Torus (fullGroup H.horizontal) T) (f : Exposes Y r S)
    (d : 2 ≤ finrank ℝ (faceSpace S)) (b : Noncommuting e (i.comp (faceSpace S).subtype))
    (z : Z.val ∈ derived (alg (fullGroup H.horizontal))) (g : ∀ μ ∈ S, 0 < μ Z) :
    globalAffinity D :=
  global_of_tests vol p hi nz (.inr (exposed_test p t f d b z g))

end QINilpotent.PaperII.Face
