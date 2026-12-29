module

public import QINilpotent.PaperII.LinearLaw.Derivative

/-! The first-order system of a fixed linear constraint on the horizontal block. -/
@[expose] public section
namespace QINilpotent.PaperII.LinearLaw
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open FiniteType Projected

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {B : G ≃ G} {k l : ℝ≥0} {v : V} {ξ : V →ₗ[ℝ] ℝ}
    {N : Submodule ℝ (V →ₗ[ℝ] V)}
    {ι : Type*} [Fintype ι] {b : Basis ι ℝ V}

theorem projected_system (b : Basis ι ℝ V) (p : LocallyLipschitz F)
    (t : ∀ᵐ x ∂μ, (Energy.gradient H F x).toLinearMap ∈ N) :
    Projected.apply (projection (Moments.matrices b b N.subtype))
      (fun q => horizontal (stratifiedLaw H) univ i (b q.2) (component H μ p (b.coord q.1))) = 0 := by
  let A := projection (Moments.matrices b b N.subtype)
  funext j
  apply LinearMap.ext
  intro φ
  let g := fun (q : ι × ι) => tested H F (b.coord q.1) (b q.2) φ
  have eq : (fun x => ∑ q, A j q * g q x) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [t] with x m
    have z := Moments.project_zero b b N.subtype j ⟨_,m⟩
    rw [Moments.project_apply] at z
    simp only [g,tested,mul_left_comm (A j _) (φ.val x),← Finset.mul_sum]
    exact mul_eq_zero_of_right _ z
  have s : (∫ x, ∑ q, A j q * g q x ∂μ) = 0 := by
    rw [integral_congr_ae eq,integral_zero]
  change _ = (0 : ℂ)
  rw [← Complex.ofReal_zero,← s,integral_finsetSum _ (fun q _ =>
    (scalar H μ p (b.coord q.1) (b q.2) φ).1.const_mul (A j q)),
    Complex.ofReal_sum,Projected.apply,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro q _
  rw [LinearMap.smul_apply,(scalar H μ p _ _ _).2,integral_const_mul,
    Complex.ofReal_mul,Complex.real_smul]

theorem finite_type (b : Basis ι ℝ V) (p : LocallyLipschitz F)
    (n : Moments.NoRankOne N.subtype)
    (t : ∀ᵐ x ∂μ, (Energy.gradient H F x).toLinearMap ∈ N) :
    ∃ m, ∀ a, killed (horizontal (stratifiedLaw H) univ i) m (component H μ p (b.coord a)) := by
  let A := projection (Moments.matrices b b N.subtype)
  obtain ⟨m,hm⟩ := identities A ((rankFree_projection _).mpr (n.arrays b b)) c
  refine ⟨m,fun a => ?_⟩
  apply killed.of_basis b
  have step := (central_horizontal (stratifiedLaw H) H.triangular univ i).reindex b
  intro w hw
  refine hm.vanish (u := fun a => component H μ p (b.coord a)) step ?_ w hw.ge a
  rintro _ ⟨j,rfl⟩
  exact (evaluate_row A _ (fun a => component H μ p (b.coord a)) j).trans
    (congrFun (projected_system b p t) j)

end QINilpotent.PaperII.LinearLaw
