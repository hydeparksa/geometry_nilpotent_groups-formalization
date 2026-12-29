module

public import QINilpotent.PaperII.RowLeaves.Close
public import QINilpotent.PaperII.RowLeaves.Fubini

/-! The image directions of two complete cosets agree. Pull a ray
back to the first leaf, then transfer its horizontal limit to the
second leaf. -/
@[expose] public section
namespace QINilpotent.PaperII.RowLeaves
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow
open QINilpotent.PaperII.Planes Variation MatrixGroup Orbit RowCriterion Retract Adapted Roots

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
open MeasureTheory Measure
variable [LocallyCompactSpace G] [IsIsometricSMul G G] {B : G ≃ G} {k l : ℝ≥0} {g h : G} {z : H.horizontal.H E}
    {a : V →ₗ[ℝ] V} {f : G → G}

def Coset (H : Stratified e D i c) (E : Submodule ℝ V) (B : G ≃ G) (g : G) (F : Submodule ℝ V) :=
  range (translated (H := H) E B g) = {n | (B g)⁻¹ * n ∈ H.horizontal.H F}

omit [IsIsometricSMul G G] in
theorem coset_of_good [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] (p : Good H E B g) : ∃ F, Coset H E B g F := by
  obtain ⟨F,u⟩ := p
  refine ⟨F,?_⟩
  simpa only [Coset,translated,Subgroup.coe_one,mul_one] using u.coset

omit [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem Coset.direction (p : Coset H E B g F) (z : H.horizontal.H E) :
    H.horizontal.p (B (g * z.val)) - H.horizontal.p (B g) ∈ F := by
  have m : (B g)⁻¹ * B (g * z.val) ∈ H.horizontal.H F :=
    (Set.ext_iff.mp p _).mp ⟨z,rfl⟩
  simpa only [H.horizontal.add,H.horizontal.inv,sub_eq_neg_add] using
    H.horizontal.project_I F (leaf_le_normalLeaf _ m)

omit [FiniteDimensional ℝ V] [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem Coset.ray (p : Coset H E B g F) (v : V) (m : v ∈ F) (r : ℝ) :
    ∃ z : H.horizontal.H E, B (g * z.val) = B g * H.horizontal.lift (r⁻¹ • v) := by
  apply (Set.ext_iff.mp p _).mpr
  change (B g)⁻¹ * (B g * H.horizontal.lift (r⁻¹ • v)) ∈ H.horizontal.H F
  rw [inv_mul_cancel_left]
  exact H.horizontal.mem_H F (F.smul_mem _ m)

theorem Coset.le (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm)
    (p : Coset H E B g F) (q : Coset H E B h W) : F ≤ W := by
  intro v m
  choose z hz using p.ray v m
  have b : ∀ᶠ r in 𝓝[>] (0:ℝ), D.δ r (z r).val ∈
      closedBall 1 (l * dist (H.horizontal.lift v) 1) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have d := hi.dist_le_mul (B (g * (z r).val)) (B g)
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,hz] at d
    have aux (x y : G) : dist (x * y) x = dist y 1 := by
      simpa only [mul_one] using dist_mul_left x y 1
    rw [aux,aux] at d
    rw [mem_closedBall,← map_one (D.δ r),D.scale hr]
    refine (mul_le_mul_of_nonneg_left d (le_of_lt hr)).trans_eq ?_
    rw [mul_left_comm,← D.scale hr,map_one,Horizontal.lift,H.horizontal.dilate hr,
      smul_inv_smul₀ (ne_of_gt hr)]
    rfl
  obtain ⟨_,u⟩ := H.horizontal.proj_lip
  apply W.isClosed_of_finiteDimensional.mem_of_tendsto
    (transfer D (z := fun r => (z r).val) b g h (u.comp hf) ?_)
  · exact .of_forall fun r => W.smul_mem _ (q.direction (z r))
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [Function.comp_apply,hz,H.horizontal.add,Horizontal.lift,H.horizontal.proj,
    add_sub_cancel_left,smul_inv_smul₀ (ne_of_gt hr)]

end QINilpotent.PaperII.RowLeaves
