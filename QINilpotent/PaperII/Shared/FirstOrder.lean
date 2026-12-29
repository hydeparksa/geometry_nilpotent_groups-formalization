module

public import QINilpotent.PaperII.Shared.Dilations

/-! The part of Pansu differentiation used for red:normal. We take a
pointwise limit at a single point and prove the inverse estimate directly.
Existence almost everywhere is a separate obligation. -/
@[expose] public section
namespace QINilpotent.PaperII
open Filter Topology NNReal
variable {G ι : Type*} [Group G] [MetricSpace G] {D : Dilations G} {E : Lines D ι}

/-- The metric error at a fixed direction, divided by the scale. -/
noncomputable def errorRatio (D : Dilations G) (F : G → G) (x u v : G) (r : ℝ) :=
  r⁻¹ * dist (F (x * D.δ r u)) (F x * D.δ r v)

def firstOrder (E : Lines D ι) (F : G → G) (x : G) : Prop :=
  ∃ A : G ≃* G, Set.BijOn A E.generators E.generators ∧
    (∀ r : ℝ, 0 < r → ∀ u, A (D.δ r u) = D.δ r (A u)) ∧
    ∀ u, Tendsto (errorRatio D F x u (A u)) (𝓝[>] 0) (𝓝 0)

variable {F : G → G} {x : G}

theorem firstOrder.of_limit [IsIsometricSMul G G] (A : G ≃* G)
    (hE : Set.BijOn A E.generators E.generators)
    (hA : ∀ r : ℝ, 0 < r → ∀ u, A (D.δ r u) = D.δ r (A u))
    (hlim : ∀ u, Tendsto (fun r => (D.δ r).symm ((F x)⁻¹ * F (x * D.δ r u)))
      (𝓝[>] 0) (𝓝 (A u))) : firstOrder E F x := by
  refine ⟨A,hE,hA,fun u => (tendsto_iff_dist_tendsto_zero.mp (hlim u)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  have pos : 0 < r := hr
  let y := (D.δ r).symm ((F x)⁻¹ * F (x * D.δ r u))
  have eq := D.scale pos y (A u)
  unfold y at eq
  rw [MulEquiv.apply_symm_apply, ← dist_mul_left (F x), mul_inv_cancel_left] at eq
  unfold errorRatio
  rw [eq, inv_mul_cancel_left₀ pos.ne']

theorem firstOrder.inverse {B : G ≃ G} {K : ℝ≥0} (h : firstOrder E B x)
    (hi : LipschitzWith K B.symm) : firstOrder E B.symm (B x) := by
  obtain ⟨A,hE,hA,ha⟩ := h
  refine ⟨A.symm,hE.symm ⟨fun _ _ => A.apply_symm_apply _, fun _ _ => A.symm_apply_apply _⟩,
    ?_,fun v => ?_⟩
  · intro r hr u
    apply A.injective
    rw [MulEquiv.apply_symm_apply, hA r hr, MulEquiv.apply_symm_apply]
  have hl := (ha (A.symm v)).const_mul (K : ℝ)
  rw [mul_zero, MulEquiv.apply_symm_apply] at hl
  refine squeeze_zero' ?_ ?_ hl
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have pos : 0 < r := hr
    unfold errorRatio
    positivity
  filter_upwards [self_mem_nhdsWithin] with r hr
  have pos : 0 < r := hr
  have bd := hi.dist_le_mul (B (x * D.δ r (A.symm v))) (B x * D.δ r v)
  rw [Equiv.symm_apply_apply, dist_comm] at bd
  unfold errorRatio
  rw [Equiv.symm_apply_apply, mul_left_comm (K : ℝ)]
  exact mul_le_mul_of_nonneg_left bd (by positivity)

theorem firstOrder.tangent [IsTopologicalGroup G] (i : ι) (g : G) (t : ℝ) (h : firstOrder E F (g * E.line i t)) :
    tangent (leaf E.generators) (fun s => F (g * E.line i s)) t := by
  obtain ⟨A,hE,hA,ha⟩ := h
  refine ⟨fun r => A (E.line i r), fun r =>
    (Subgroup.closure E.generators).le_topologicalClosure
      (Subgroup.subset_closure (hE.mapsTo ⟨i,r,rfl⟩)), ?_⟩
  have hu := (ha (E.line i 1)).comp tendsto_abs_nhdsNE_zero
  have hv := (ha (E.line i (-1))).comp tendsto_abs_nhdsNE_zero
  have hl := hu.add hv
  rw [add_zero] at hl
  refine squeeze_zero (fun r => by positivity) (fun r => ?_) hl
  simp only [Function.comp_apply, errorRatio, E.add, ← mul_assoc]
  rcases lt_trichotomy r 0 with hr | hr | hr
  · have hp := abs_pos.mpr hr.ne
    apply le_add_of_nonneg_of_le (by positivity)
    rw [← hA _ hp, E.dilate hp, mul_neg_one, abs_of_neg hr, neg_neg]
  · simp [hr]
  · have hp := abs_pos.mpr hr.ne'
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [← hA _ hp, E.dilate hp, mul_one, abs_of_pos hr]

end QINilpotent.PaperII
