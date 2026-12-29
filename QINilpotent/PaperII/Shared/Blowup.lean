module

public import QINilpotent.PaperII.Shared.Haar

/-! The differential of a bilipschitz map. The lower bound survives
pointwise limits. For surjectivity take a converging subsequence of the
preimages of a fixed target under the rescaled maps. -/
@[expose] public section
namespace QINilpotent.PaperII
open Filter Metric Topology NNReal
variable {G : Type*} [Group G] [MetricSpace G] (D : Dilations G)

include D in
theorem compact_ball_one [LocallyCompactSpace G] (r : ℝ) :
    IsCompact (closedBall (1 : G) r) := by
  obtain ⟨s,hs,hc⟩ := exists_isCompact_closedBall (1 : G)
  let a := (|r| + 1) / s
  have ha : 0 < a := by unfold a; positivity
  apply (hc.image (D.continuous ha)).of_isClosed_subset isClosed_closedBall
  intro x hx
  refine ⟨(D.δ a).symm x, ?_, MulEquiv.apply_symm_apply _ _⟩
  rw [mem_closedBall, ← mul_le_mul_iff_right₀ ha, ← D.scale ha,
    MulEquiv.apply_symm_apply, map_one]
  rw [show a * s = |r| + 1 from div_mul_cancel₀ _ hs.ne']
  exact (mem_closedBall.mp hx).trans ((le_abs_self r).trans (le_add_of_nonneg_right zero_le_one))

def rescale (F : G → G) (x : G) (r : ℝ) (u : G) : G :=
  (D.δ r).symm ((F x)⁻¹ * F (x * D.δ r u))

theorem rescale_one (F : G → G) (x : G) (r : ℝ) : rescale D F x r 1 = 1 := by
  simp [rescale]

theorem rescale_inv (B : G ≃ G) (x : G) (r : ℝ) (u : G) :
    rescale D B.symm (B x) r (rescale D B x r u) = u := by
  simp [rescale]

variable [IsIsometricSMul G G] {K J : ℝ≥0}

theorem rescale_lip {F : G → G} (hf : LipschitzWith K F)
    (x : G) {r : ℝ} (hr : 0 < r) : LipschitzWith K (rescale D F x r) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [← mul_le_mul_iff_right₀ hr, ← D.scale hr, mul_left_comm r, ← D.scale hr]
  simp only [rescale, MulEquiv.apply_symm_apply, dist_mul_left]
  simpa only [dist_mul_left] using hf.dist_le_mul (x * D.δ r u) (x * D.δ r v)

variable {D} {B : G ≃ G} {x : G} {A : G → G}

def limitAt (D : Dilations G) (F : G → G) (x : G) (A : G → G) : Prop :=
  ∀ u, Tendsto (fun r => rescale D F x r u) (𝓝[>] 0) (𝓝 (A u))

theorem limitAt.lower (h : limitAt D B x A) (hi : LipschitzWith J B.symm) (u v : G) :
    dist u v ≤ (J : ℝ) * dist (A u) (A v) := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (((h u).dist (h v)).const_mul (J : ℝ))
  filter_upwards [self_mem_nhdsWithin] with r hr
  have b := (rescale_lip D hi (B x) (show 0 < r from hr)).dist_le_mul
    (rescale D B x r u) (rescale D B x r v)
  simpa only [rescale_inv] using b

theorem limitAt.bijective [LocallyCompactSpace G] (h : limitAt D B x A)
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) : Function.Bijective A := by
  constructor
  · intro u v huv
    have d := h.lower hi u v
    rw [huv, dist_self, mul_zero] at d
    exact dist_eq_zero.mp (le_antisymm d dist_nonneg)
  intro v
  let r (n : ℕ) := (n : ℝ)⁻¹
  have hr : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  let u (n : ℕ) := rescale D B.symm (B x) (r n) v
  have bound : ∃ᶠ n in atTop, u n ∈ closedBall (1 : G) ((J : ℝ) * dist v 1) := by
    apply Eventually.frequently
    filter_upwards [hr.eventually self_mem_nhdsWithin] with n hn
    have b := (rescale_lip D hi (B x) (show 0 < r n from hn)).dist_le_mul v 1
    rwa [rescale_one, ← mem_closedBall] at b
  obtain ⟨a,_,φ,hφ,ha⟩ := (compact_ball_one D _).tendsto_subseq' bound
  have hp := hr.comp hφ.tendsto_atTop
  refine ⟨a, tendsto_nhds_unique ((h a).comp hp) (tendsto_iff_dist_tendsto_zero.mpr ?_)⟩
  have lim := (tendsto_iff_dist_tendsto_zero.mp ha).const_mul (K : ℝ)
  rw [mul_zero] at lim
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ lim
  filter_upwards [hp.eventually self_mem_nhdsWithin] with n hn
  have b := (rescale_lip D hf x (show 0 < r (φ n) from hn)).dist_le_mul (u (φ n)) a
  have id : rescale D B x (r (φ n)) (u (φ n)) = v := by
    simpa [u] using rescale_inv D B.symm (B x) (r (φ n)) v
  rw [id, dist_comm] at b
  exact b

end QINilpotent.PaperII
