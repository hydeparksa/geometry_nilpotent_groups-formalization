module

public import QINilpotent.PaperI.EstimateRapid.Schwartz
public import QINilpotent.PaperI.EstimateRapid.Tensor

/-! Restriction to a slice is jointly bounded in the frozen coordinate.
The mean value theorem in that coordinate gives continuity of the slices
in the Schwartz topology. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

variable {I : Type*} {z : I → ℝ} {E F W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem slice_jet {g : E × F → W} (hg : ContDiff ℝ ∞ g) (a : E) (x : F) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun t => g (a,t)) x‖ ≤ ‖iteratedFDeriv ℝ n g (a,x)‖ := by
  let T := ContinuousLinearMap.inr ℝ E F
  have ht : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one (by intro y; simp [T, Prod.norm_def])
  have sm : ContDiff ℝ ∞ (fun p => g ((a,0)+p)) := hg.comp (contDiff_const.add contDiff_id)
  simpa only [iteratedFDeriv_comp_add_left,T,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,
    add_zero,zero_add] using jet_contraction sm T ht x n

theorem Rapid.slice {g : I → E × F → W} (h : Rapid z g) (a : I → E) :
    Rapid z (fun i x => g i (a i,x)) := by
  refine ⟨fun i => (h.smooth i).comp (contDiff_const.prodMk contDiff_id),fun k n => ?_⟩
  obtain ⟨d,hd⟩ := h.bound k n
  exact ⟨d,fun i j hj x => le_trans (mul_le_mul
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_snd_le (a i,x)) _) _)
    (slice_jet (h.smooth i) (a i) x j) (norm_nonneg _) (by positivity)) (hd i j hj _)⟩

noncomputable def sliceMap (g : 𝓢(E × F, W)) (a : E) : 𝓢(F, W) :=
  ((Rapid.unit g).slice (fun _ => a)).schwartz ()

theorem slice_apply (g : 𝓢(E × F, W)) (a : E) (x : F) : sliceMap g a x = g (a,x) := rfl

theorem slice_difference (g : 𝓢(E × F, W)) (a b : E) (x : F) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (⇑(sliceMap g a - sliceMap g b)) x‖ ≤
      ‖iteratedFDeriv ℝ n g (a,x) - iteratedFDeriv ℝ n g (b,x)‖ := by
  let t (r : E) := fun p : E × F => g ((r,0) + p)
  have st (r : E) : ContDiff ℝ ∞ (t r) := g.smooth'.comp (contDiff_const.add contDiff_id)
  have eq : ⇑(sliceMap g a - sliceMap g b) = fun v : F => (t a - t b) (0,v) := by
    funext v
    change g (a,v) - g (b,v) = g ((a,0)+(0,v)) - g ((b,0)+(0,v))
    simp
  rw [eq]
  apply (slice_jet ((st a).sub (st b)) 0 x n).trans
  change ‖iteratedFDeriv ℝ n (t a - t b) (0,x)‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((st a).of_le (by simp)).contDiffAt
    ((st b).of_le (by simp)).contDiffAt]
  simp [t, iteratedFDeriv_comp_add_left]

theorem slice_lipschitz (g : 𝓢(E × F, W)) (k n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b, SchwartzMap.seminorm ℝ k n (sliceMap g a - sliceMap g b) ≤
      C * ‖a-b‖ := by
  obtain ⟨d,hd⟩ := (Rapid.unit g).jet k (n+1)
  simp only [abs_zero,add_zero] at hd
  refine ⟨2^d,by positivity,fun a b => SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
    (fun x => ?_)⟩
  let S := {p : E × F | p.2 = x}
  have cv : Convex ℝ S := (convex_singleton (𝕜 := ℝ) x).linear_preimage
    (LinearMap.snd ℝ E F)
  have h : ∀ p ∈ S, ‖fderiv ℝ (iteratedFDeriv ℝ n g) p‖ ≤ 2^d / (1+‖x‖)^k := by
    intro p hp
    rw [norm_fderiv_iteratedFDeriv, ← (show p.2 = x from hp)]
    exact (hd () _ le_rfl p).trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_snd_le p) _) _))
  have le := cv.norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => (g.smooth'.iteratedFDeriv_right (by simp : (1:ℕ∞ω)+(n:ℕ∞ω) ≤ ∞)).differentiable
      (by simp) p) h (show (b,x) ∈ S from rfl) (show (a,x) ∈ S from rfl)
  rw [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] at le
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) k)
    ((slice_difference g a b x n).trans le) (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by field_simp)

theorem slice_continuous (g : 𝓢(E × F, W)) : Continuous (sliceMap g) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  apply ((schwartz_withSeminorms ℝ F W).tendsto_nhds _ _).mpr
  rintro ⟨k,n⟩ ε he
  obtain ⟨C,hC,h⟩ := slice_lipschitz g k n
  filter_upwards [ball_mem_nhds b (div_pos he hC)] with a ha
  have lt := mem_ball.mp ha
  rw [dist_eq_norm,lt_div_iff₀' hC] at lt
  exact (h a b).trans_lt lt

end QINilpotent.PaperI.Estimates
