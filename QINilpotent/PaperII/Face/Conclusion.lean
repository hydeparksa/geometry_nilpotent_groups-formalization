module

public import QINilpotent.PaperII.Face.Criterion
public import QINilpotent.PaperII.Face.Separation

/-! Paper II, Proposition red:face. Here a face has its usual
convex-geometric meaning, a convex extreme subset of the polytope.
Only the weights on the face enter the horizontal subspace. -/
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
    {E F : Submodule ℝ V} {Q X : V →L[ℝ] V} {B : L →L[ℝ] L}
    {T : Submodule ℝ (V →L[ℝ] V)} {Y Z : T} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}
    {M : Subgroup (V ≃ₗ[ℝ] V)} {α β μ ν : T →ₗ[ℝ] ℝ}

variable {P : Set (T →ₗ[ℝ] ℝ)}

theorem expose_face (t : Torus (fullGroup H.horizontal) T)
    (eP : IsExtreme ℝ (convexHull ℝ (hWeights T)) P) (cP : Convex ℝ P)
    (d : 2 ≤ finrank ℝ (faceSpace (hWeights T ∩ P))) :
    ∃ (Y : T) (r : ℝ), Exposes Y r (hWeights T ∩ P) := by
  have k : P.Nonempty := by
    by_contra v
    have eq : faceSpace (hWeights T ∩ P) = ⊥ :=
      eq_bot_iff.mpr (face_le fun μ m => (v ⟨μ,m.2⟩).elim)
    rw [eq] at d
    norm_num at d
  obtain ⟨l,r,a,b⟩ := supporting_form t.finite_horizontal eP cP k
  obtain ⟨Y,hY⟩ := (Module.evalEquiv ℝ T).surjective l
  have eq (μ : T →ₗ[ℝ] ℝ) : μ Y = l μ := LinearMap.congr_fun hY μ
  refine ⟨Y,r,inter_subset_left,?_,?_⟩
  · intro μ m
    rw [eq]
    by_cases v : μ ∈ P
    · exact (a μ v).le
    exact (b μ m v).le
  · intro μ m
    rw [eq]
    exact ⟨fun u => a μ u.2,fun u => ⟨m,by_contra fun v => (b μ m v).ne u⟩⟩

open MeasureTheory Measure Energy

variable [MeasurableSpace G] [BorelSpace G] (vol : Measure G) [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
include vol

theorem red_face (p : PolarGroup (fullGroup H.horizontal))
    (hi : Adapted.Irreducible (fullGroup H.horizontal))
    (nz : ∃ x y z, H.tensor.T x y z ≠ 0) (t : Torus (fullGroup H.horizontal) T)
    (eP : IsExtreme ℝ (convexHull ℝ (hWeights T)) P) (cP : Convex ℝ P)
    (d : 2 ≤ finrank ℝ (faceSpace (hWeights T ∩ P)))
    (b : Noncommuting e (i.comp (faceSpace (hWeights T ∩ P)).subtype))
    (z : Z.val ∈ derived (alg (fullGroup H.horizontal)))
    (g : ∀ μ ∈ hWeights T ∩ P, 0 < μ Z) : globalAffinity D := by
  obtain ⟨Y,r,f⟩ := expose_face t eP cP d
  exact exposed_affinity vol p hi nz t f d b z g

end QINilpotent.PaperII.Face
