module

public import QINilpotent.PaperII.ShortProjection.Source
public import QINilpotent.PaperII.ShortProjection.Pair

/-! Splitting the projection on graded transformations preserving the face. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup Orbit Retract Adapted Roots
open QINilpotent.PaperII.Span Strings Diagram Parabolic
open Stratified Admissible Flow
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
    {K J : ℝ≥0} {g : G} {a : V ≃ₗ[ℝ] V} {U : G ≃* G} {z : H.horizontal.H E}
    {π : G →* H.horizontal.H E}

def Retracts (H : Stratified e D i c) (E : Submodule ℝ V) (π : G →* H.horizontal.H E) :=
  Graded (H.leafChart E) (leafIncl e i E) e i π E.orthogonalProjectionOnto.toLinearMap

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [IsIsometricSMul G G] in
theorem Retracts.fixed (r : Retracts H E π) (v : V) (m : v ∈ E) :
    (π (H.horizontal.lift v)).val = H.horizontal.lift v := by
  have p := Graded.lift r v
  change (π (e.exp (i v))).val = e.exp (i v)
  rw [p]
  exact congrArg (fun w => e.exp (i w)) (Submodule.starProjection_eq_self_iff.mpr m)

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [IsIsometricSMul G G] in
theorem Retracts.graded (r : Retracts H E π) :
    Graded e i e i ((H.horizontal.H E).subtype.comp π) E.starProjection.toLinearMap :=
  ⟨continuous_subtypeVal.comp (Graded.cont r),fun v => congrArg Subtype.val (Graded.lift r v)⟩

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [IsIsometricSMul G G] in
theorem Retracts.projected (r : Retracts H E π) (u : extendsBlock H.horizontal a U)
    (p : push (operator a) E = E) (z : H.horizontal.H E) : (π (U z.val)).val = U z.val := by
  let f (z : H.horizontal.H E) := (π (U z.val)).val * (U z.val)⁻¹
  have inv (v : E) (x : H.horizontal.H E) : f (x * (H.leaf E).horizontal.lift v) = f x := by
    have m : a v ∈ push (operator a) E := ⟨_,v.property,rfl⟩
    rw [p] at m
    simp only [f,Subgroup.coe_mul,H.leaf_lift,map_mul,u.2,r.fixed _ m,mul_inv_rev,
      mul_assoc,mul_inv_cancel_left]
  exact mul_inv_eq_one.mp (((H.leaf E).generates.constant inv z).trans (by simp [f]))

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [IsIsometricSMul G G] in
theorem Retracts.bijective (r : Retracts H E π) (u : extendsBlock H.horizontal a U)
    (p : push (operator a) E = E) :
    Function.Bijective (π.comp (U.toMonoidHom.comp (H.horizontal.H E).subtype)) := by
  let A := π.comp (U.toMonoidHom.comp (H.horizontal.H E).subtype)
  refine ⟨fun x y h => Subtype.ext (U.injective ?_),fun y => ?_⟩
  · rw [← r.projected u p x,← r.projected u p y]
    exact congrArg Subtype.val h
  · have im : A.range = ⊤ := by
      apply (H.leaf E).generate_of_contains
      intro v
      have m : v.val ∈ push (operator a) E := p.symm ▸ v.property
      obtain ⟨x,hx,t⟩ := m
      refine ⟨(H.leaf E).horizontal.lift ⟨x,hx⟩,Subtype.ext ?_⟩
      change (π (U (H.horizontal.lift x))).val = H.horizontal.lift v.val
      rw [u.2,r.fixed _ (show a x ∈ E from t.symm ▸ v.property)]
      exact congrArg H.horizontal.lift t
    exact show y ∈ A.range by rw [im];exact Subgroup.mem_top _

end QINilpotent.PaperII.Short
