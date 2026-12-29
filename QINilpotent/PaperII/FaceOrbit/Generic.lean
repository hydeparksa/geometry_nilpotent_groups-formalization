module

public import QINilpotent.PaperII.LinearLaw.Conclusion
public import QINilpotent.PaperII.Loss.Conclusion

/-! A rank bound on the transverse chart extends to every translate.
Test injectivity on a section of the projected image. -/
@[expose] public section
namespace QINilpotent.PaperII.FaceOrbit
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

theorem transverse (g : ClosedGroup G) (E : Submodule ℝ V) :
    ∀ᶠ B in GenericFrame.generic G, Orbit.Transverse E (push B E) := by
  have t : Generic.test E.subtypeL 1 ≠ 0 := by
    apply Generic.passes.mpr
    intro x y e
    simpa using e
  filter_upwards [GenericFrame.nonzero g (Generic.analytic E.subtypeL) (principal_one _) t] with B h
  have a := Generic.trans h
  change Orbit.Transverse E (push B (LinearMap.range E.subtype)) at a
  rwa [Submodule.range_subtype] at a

theorem extend (g : ClosedGroup G) (a : A ∈ MatrixGroup.principal G)
    (h : ∀ B ∈ MatrixGroup.principal G, Orbit.Transverse E (push B E) →
      finrank ℝ ((push B E).map F.orthogonalProjectionOnto.toLinearMap) ≤ n) :
    finrank ℝ ((push A E).map F.orthogonalProjectionOnto.toLinearMap) ≤ n := by
  let P := F.orthogonalProjectionOnto
  let M := (P.comp A).toLinearMap
  change finrank ℝ ((E.map A.toLinearMap).map P.toLinearMap) ≤ n
  rw [← Submodule.map_comp]
  obtain ⟨s,w⟩ := (M.submoduleMap E).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (M.submoduleMap_surjective E))
  let L := E.subtypeL.comp s.toContinuousLinearMap
  have u : Function.Injective (P.comp (A.comp L)) := by
    intro x y e
    have d : ((M.submoduleMap E) ∘ₗ s) x = ((M.submoduleMap E) ∘ₗ s) y := Subtype.ext e
    rwa [w] at d
  obtain ⟨B,b,r,k⟩ := ((GenericFrame.mem g).and
    ((transverse g E).and (GenericFrame.injective g a u))).exists
  have p : LinearMap.range (P.comp (B.comp L)).toLinearMap ≤ (push B E).map P.toLinearMap := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,⟨_,(s x).property,rfl⟩,rfl⟩
  have v := (Submodule.finrank_mono p).trans (h B b r)
  rwa [LinearMap.finrank_range_of_inj k] at v

end QINilpotent.PaperII.FaceOrbit
