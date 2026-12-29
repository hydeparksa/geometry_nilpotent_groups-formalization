module

public import QINilpotent.PaperII.ShortProjection.Retraction
public import QINilpotent.PaperII.ShortBlowdown.Degree

/-! The projected map stays horizontally close to the induced automorphism. The first two layers of the transverse displacement are bounded uniformly on the leaf. -/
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

def PairBound {X : Type*} (H : Stratified e D i c) (u : X → G) : Prop :=
  ∃ S : Set G, IsCompact S ∧ ∀ x, ∃ y ∈ S, pair H (u x) = pair H y

omit [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] [FiniteDimensional ℝ V] in
theorem rotated_pair (g : G) (E : Submodule ℝ V) (b : TwoBound H B)
    (u : extendsBlock H.horizontal a U) : PairBound H
      (fun z : H.horizontal.H E => (U z.val)⁻¹ * rotated H E B g U z) := by
  obtain ⟨S,hS,k⟩ := b
  refine ⟨_,hS.image u.1.cont,fun z => ?_⟩
  obtain ⟨y,hy,t⟩ := k (g * z.val)
  refine ⟨_,mem_image_of_mem U hy,?_⟩
  have p := graded_pair H (A := U.toMonoidHom) (b := a.toLinearMap) ⟨u.1.cont,u.2⟩ t
  change pair H (U _) = pair H (U _) at p
  simpa only [map_mul,map_inv,mul_inv_rev,rotated,mul_assoc] using! p

omit [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] in
theorem Retracts.close (r : Retracts H E π) (g : G) (b : TwoBound H B)
    (u : extendsBlock H.horizontal a U) :
    ∃ C : ℝ, ∀ z : H.horizontal.H E, ‖(H.leaf E).horizontal.p (π (rotated H E B g U z)) -
      (H.leaf E).horizontal.p (π (U z.val))‖ ≤ C := by
  obtain ⟨S,hS,k⟩ := rotated_pair g E b u
  obtain ⟨C,c⟩ := hS.exists_bound_of_continuousOn
    ((H.leaf E).horizontal.cont.comp (Graded.cont r)).continuousOn
  refine ⟨C,fun z => ?_⟩
  obtain ⟨y,m,t⟩ := k z
  have eq : H.horizontal.p ((U z.val)⁻¹ * rotated H E B g U z) = H.horizontal.p y :=
    congrArg Prod.fst t
  have q : (H.leaf E).horizontal.p (π ((U z.val)⁻¹ * rotated H E B g U z)) =
      (H.leaf E).horizontal.p (π y) := by
    rw [Graded.horizontal r _ H,Graded.horizontal r _ H,eq]
  rw [map_mul,map_inv,(H.leaf E).horizontal.add,(H.leaf E).horizontal.inv,neg_add_eq_sub] at q
  rw [q]
  exact c y m

omit [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] in
theorem Retracts.bounded (r : Retracts H E π) (g : G) (b : TwoBound H B)
    (u : extendsBlock H.horizontal a U) (p : push (operator a) E = E) :
    PairBound H (fun z => (π (rotated H E B g U z)).val⁻¹ * rotated H E B g U z) := by
  obtain ⟨S,hS,k⟩ := rotated_pair g E b u
  let R := (H.horizontal.H E).subtype.comp π
  have cr := r.graded.cont
  refine ⟨_,hS.image (cr.inv.mul continuous_id),fun z => ?_⟩
  obtain ⟨y,m,t⟩ := k z
  refine ⟨_,mem_image_of_mem _ m,?_⟩
  have h := split_pair H r.graded t
  have eq : R (U z.val) = U z.val := r.projected u p z
  change pair H ((R _ )⁻¹ * _) = pair H ((R y)⁻¹ * y) at h
  rw [map_mul,map_inv,eq,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at h
  exact h

end QINilpotent.PaperII.Short
