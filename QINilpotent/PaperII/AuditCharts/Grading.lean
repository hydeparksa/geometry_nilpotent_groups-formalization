module

public import QINilpotent.PaperII.AuditOnto.Embedding
public import QINilpotent.PaperII.Automorphisms.Graph

/-! A graded topological automorphism in the proof is a linear Lie automorphism of the exponential coordinates preserving every stratum, and conversely. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    (H : Stratified e D i c) [IsIsometricSMul G G]

def chartAffine (e : ExpChart G L) (i : V →ₗ[ℝ] L) (F : G → G) : Prop :=
  ∃ A : L ≃ₗ[ℝ] L, (∀ x y, A (e.ad x y) = e.ad (A x) (A y)) ∧
    (∀ j, (stratum e i j).map A.toLinearMap = stratum e i j) ∧
    ∀ x, F (e.exp x) = F 1 * e.exp (A x)

omit [IsTopologicalGroup G] in
theorem graded_lip [LocallyCompactSpace G] {U : G ≃* G} (h : GradedAut D U) :
    ∃ K : ℝ≥0, LipschitzWith K U := by
  let f (g : G) := dist (U g) 1
  obtain ⟨K,b⟩ := homogeneous_bound (f := f) (j := 1) (D := D)
    (h.cont.dist continuous_const) (by simp [f]) (by
      intro r hr g
      simpa only [f,h.graded r hr,pow_one,smul_eq_mul,map_one] using D.scale hr (U g) 1)
  refine ⟨K,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have q (x y : G) : dist (x⁻¹*y) 1 = dist x y := by
    rw [← dist_mul_left x,mul_inv_cancel_left,mul_one,dist_comm]
  simpa only [f,map_mul,map_inv,pow_one,Real.norm_of_nonneg dist_nonneg,q] using b (x⁻¹*y)

variable {F : G → G}
include H

theorem to_chart (h : gradedAffine D F) : chartAffine e i F := by
  obtain ⟨U,u,f⟩ := h
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨_,k⟩ := graded_lip u
  obtain ⟨a,g⟩ := H.hom_lift (A := U.toMonoidHom) k
  have p := H.tensor_equiv u.cont U.injective g
  let A := e.logHom e U.toMonoidHom u.cont
  have b : Function.Bijective A := Degree.linear_bijective e u.cont U.bijective
  have d (x y : L) : A (e.ad x y) = e.ad (A x) (A y) :=
    ExpChart.logHom_ad H.smooth H.smooth _ _ _ _
  refine ⟨LinearEquiv.ofBijective A.toLinearMap b,d,?_,fun x => ?_⟩
  · exact map_stratum (e := e) (d := e) (i := i) (j := i) _ a p.1.2 (H.log_lift u.cont g) d
  exact (f _).trans (congrArg (F 1 * ·) (e.exp_logHom e U.toMonoidHom u.cont x).symm)

omit [IsIsometricSMul G G] in
theorem from_chart (h : chartAffine e i F) : gradedAffine D F := by
  obtain ⟨A,b,g,f⟩ := h
  let a := H.first.comp (A.toLinearMap.comp i)
  have gr (j) (x) (hx : x ∈ stratum e i j) : A x ∈ stratum e i j := by
    rw [← g j]
    exact ⟨x,hx,rfl⟩
  have eq (v) : A (i v) = i (a v) :=
    (H.layer_eq (gr 0 _ (mem_first_stratum e i v))).symm.trans (H.incl_first _).symm
  have inj : Function.Injective a := fun x y k =>
    H.injective (A.injective (by rw [eq,eq,k]))
  let u := LinearEquiv.ofBijective a ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  obtain ⟨U,t,m⟩ := Variation.realise_of_inverse H (a := u) (A := A.toLinearMap.toContinuousLinearMap)
    (B := A.symm.toLinearMap.toContinuousLinearMap) A.symm_apply_apply A.apply_symm_apply b gr eq
  refine ⟨U,t.1,fun x => ?_⟩
  obtain ⟨z,rfl⟩ := e.exp.surjective x
  exact (f z).trans (congrArg (F 1 * ·) (m z))

end QINilpotent.PaperII.Audit
