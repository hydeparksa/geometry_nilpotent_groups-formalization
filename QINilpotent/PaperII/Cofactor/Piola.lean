module

public import QINilpotent.PaperII.Cofactor.Chain
public import QINilpotent.PaperII.Forms.Target

/-! The signed horizontal Piola identity. The same calculation with
a target test gives a local formula for the signed image measure. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified
open Module NNReal MeasureTheory Measure Filter Topology Metric Set
open scoped ContDiff
open Forms
open Weak

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [LocallyCompactSpace G] [IsIsometricSMul G G] {F : G → G} {x : G}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]

theorem cofactor_field (hf : LocallyLipschitz F) (Y : V) :
    LocalField μ (H.cofactorField F Y) :=
  (H.pansu_field μ hf).postcomp (H.first.toContinuousLinearMap.continuous.comp
    (adjugate_continuous (i Y)))

theorem cofactor_divergence (hf : LocallyLipschitz F) (Y : V) :
    divFree μ e i (H.cofactorField F Y) := by
  rcases subsingleton_or_nontrivial L with sub|nt
  · intro χ
    have z (v : V) : i v = 0 := Subsingleton.elim _ _
    simp only [z,map_zero,integral_zero]
  let u := finBasisOfFinrankEq ℝ L (Nat.sub_add_cancel (finrank_pos_iff.mpr nt)).symm
  have hw : chainWeight e D (H.dimension - 1 + 1) (simple u) := by
    rw [Nat.sub_add_cancel (dimension_pos H u)]
    exact volume_weight H u
  unfold cofactorField
  simp only [adjugate_eq u]
  exact source H μ (volume_cycle H u) (top_closed H u _) hw (interior_weight H u Y) hf

omit [LocallyCompactSpace G] [IsIsometricSMul G G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [FiniteDimensional ℝ V] in
theorem b_volume {n : ℕ} (u : Basis (Fin (n+1)) ℝ L) (A : L →L[ℝ] L) (Y : V) :
    b H (push A (simple u)) (interior u (i Y)) = A.det • Y := by
  have hc : contract (simple u) (interior u (i Y)) = i Y := by
    have eq := cofactor_mul u (ContinuousLinearMap.id ℝ L) (i Y)
    have h1 : (ContinuousLinearMap.id ℝ L).det = 1 := LinearMap.det_id
    rw [h1,one_smul] at eq
    exact eq
  have ht : contract (push A (simple u)) (interior u (i Y)) = A.det • i Y := by
    apply form_sep
    intro ξ
    rw [contract_eq,push_apply,top_pull u,map_smul,map_smul,← contract_eq,hc]
  rw [b,ht,map_smul,H.first_incl]

include H in
theorem signed_image (hf : LocallyLipschitz F) (Y : V)
    (η : Kernel e) (hp : IsCompact (F ⁻¹' tsupport η.val)) :
    (∫ x, signed e D F x * gradient e η.val (F x) (i Y) ∂μ) = 0 := by
  rcases subsingleton_or_nontrivial L with sub|nt
  · rw [show i Y = 0 from Subsingleton.elim _ _]
    simp
  let u := finBasisOfFinrankEq ℝ L (Nat.sub_add_cancel (finrank_pos_iff.mpr nt)).symm
  have hw : chainWeight e D (H.dimension - 1 + 1) (simple u) := by
    rw [Nat.sub_add_cancel (dimension_pos H u)]
    exact volume_weight H u
  simpa only [H.b_volume,map_smul,smul_eq_mul] using!
    target H μ (volume_cycle H u) (top_closed H u _) hw (interior_weight H u Y) hf η hp

end QINilpotent.PaperII.Stratified
