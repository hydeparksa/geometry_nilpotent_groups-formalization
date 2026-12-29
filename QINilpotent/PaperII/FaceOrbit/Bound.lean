module

public import QINilpotent.PaperII.FaceOrbit.Intersection

/-! The rank estimate in the proof of mult:wall. On a lowering
chart the projected map factors through the common face. -/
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

theorem bound (g : Generated G D μ) (i : I ⊆ nodes G D) (j : J ⊆ nodes G D)
    (a : A ∈ MatrixGroup.principal G) :
    finrank ℝ ((push A (piece μ I)).map (piece μ J).orthogonalProjectionOnto.toLinearMap) ≤
      finrank ℝ ↥(piece μ I ⊓ piece μ J) := by
  rw [intersection g i j]
  obtain ⟨H,d⟩ := outside g.toChamber i
  apply extend g.closed a
  intro B b t
  have v : push B (piece μ I) ∈ (fun X => push (exp X) (piece μ I)) '' (lowering G H : Set _) :=
    (common_chart g.torus g.closed g.polar (g.exposes d)) ▸
      (show push B (piece μ I) ∈ {F ∈ orbit G (faceSpace (Parabolic.weights μ I)) |
        Orbit.Transverse (faceSpace (Parabolic.weights μ I)) F} from ⟨⟨B,b,rfl⟩,t⟩)
  obtain ⟨X,u,e⟩ := v
  rw [← e]
  let P := (piece μ J).orthogonalProjectionOnto
  refine le_trans (Submodule.finrank_mono ?_)
    (Submodule.finrank_map_le (P.comp (exp X)).toLinearMap (piece μ (I ∩ J)))
  rintro _ ⟨_,⟨x,m,rfl⟩,rfl⟩
  refine ⟨_,project_mem g i j m,?_⟩
  have h := preserves_exp (off g j (lower g.toChamber d u)) _
    (Submodule.sub_starProjection_mem_orthogonal (K := piece μ J) x)
  have f := Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr h
  rw [map_sub,map_sub,sub_eq_zero] at f
  exact f.symm

end QINilpotent.PaperII.FaceOrbit
