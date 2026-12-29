module

public import QINilpotent.PaperII.SymplecticAction.Centre

/-! Each opposite pair has degree two and the same weight for the full split torus. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {P Q R : V →L[ℝ] V}
namespace Six
variable (d : Six (fullGroup H.horizontal) Y μ α β γ x P Q R)
include d

omit d in
def pairWeight (μ α β γ : T →ₗ[ℝ] ℝ) := μ+μ-returnLoss α β γ

theorem scalar (p : 0 < r) :
    Bivector.Carries (D.linear e r) (i ∘ vectors x P Q R) (r^2) ∧
    D.linear e r (centre e i x P Q R) = (r^2) • centre e i x P Q R := by
  refine ⟨?_,H.weight (stratum_restrict e i _ _ d.central) p⟩
  intro n C
  exact Bivector.diagonal (w := fun _ => r) (A := D.linear e r) (w₀ := i ∘ vectors x P Q R)
    (fun j => H.linear_first p _) (pow_two r).symm (pow_two r).symm (pow_two r).symm C

theorem torus (Z : T) :
    Bivector.Carries (extend H (flow Z.val 1)) (i ∘ vectors x P Q R)
      (Real.exp (pairWeight μ α β γ Z)) ∧
    extend H (flow Z.val 1) (centre e i x P Q R) =
      Real.exp (pairWeight μ α β γ Z) • centre e i x P Q R := by
  let w (j : Fin 6) := Real.exp (labels μ α β γ j Z)
  have k := d.frame.torus.le Z.property
  have v (j) : extend H (flow Z.val 1) (i (vectors x P Q R j)) = w j • i (vectors x P Q R j) := by
    rw [flow_first H k,flow_eigen (mem_hSpace.mp (d.weight j) Z),one_mul,map_smul]
  have a : w 0*w 5 = Real.exp (pairWeight μ α β γ Z) := by
    unfold w
    rw [← Real.exp_add]
    congr 1
    norm_num [labels,pairWeight,returnLoss]; ring
  have b : w 1*w 4 = Real.exp (pairWeight μ α β γ Z) := by
    unfold w
    rw [← Real.exp_add]
    congr 1
    norm_num [labels,pairWeight,returnLoss]; ring
  have c : w 2*w 3 = Real.exp (pairWeight μ α β γ Z) := by
    unfold w
    rw [← Real.exp_add]
    congr 1
    norm_num [labels,pairWeight,returnLoss]; ring
  refine ⟨?_,?_⟩
  · intro n C
    exact Bivector.diagonal (w := w) (A := extend H (flow Z.val 1))
      (w₀ := i ∘ vectors x P Q R) v a b c C
  change extend H _ (e.ad (i (vectors x P Q R 0)) (i (vectors x P Q R 5))) = _
  rw [flow_ad H k,v,v,map_smul e.ad,smul_apply,map_smul,smul_smul,a]
  rfl

end Six

end QINilpotent.PaperII.Higher
