module

public import QINilpotent.PaperI.ChoiceBands.Signs

/-! A sequence of linear forms diverges on every vector outside one hyperplane, after extraction. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem direction (p : ℕ → (V →L[ℝ] ℝ)) (z : V) (hz : ∀ n : ℕ, (n : ℝ) < |p n z|) :
    ∃ q : V →L[ℝ] ℝ, q ≠ 0 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ v, q v ≠ 0 → Tendsto (fun n => |p (φ n) v|) atTop atTop := by
  have ne (n : ℕ) : p n ≠ 0 := by
    intro he
    have := hz n
    simp [he] at this
    exact (Nat.cast_nonneg _).not_gt this
  have lim : Tendsto (fun n => ‖p n‖) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ) / (1 + ‖z‖)) (fun n => ?_)
      (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity))
    rw [div_le_iff₀ (by positivity)]
    have b := (p n).le_opNorm z
    rw [Real.norm_eq_abs] at b
    linarith [hz n,norm_nonneg (p n)]
  let d (n : ℕ) := ‖p n‖⁻¹ • p n
  have mem (n : ℕ) : d n ∈ Metric.sphere (0 : V →L[ℝ] ℝ) 1 := by
    simpa [Metric.mem_sphere,d] using norm_smul_inv_norm (𝕜 := ℝ) (ne n)
  obtain ⟨q,hq,φ,hφ,t⟩ := (isCompact_sphere _ _).tendsto_subseq mem
  refine ⟨q,?_,φ,hφ,fun v hv => ?_⟩
  · intro l
    simp [l] at hq
  have co : Continuous (fun f : V →L[ℝ] ℝ => f v) := continuous_id.clm_apply continuous_const
  have ev : Tendsto (fun n => d (φ n) v) atTop (𝓝 (q v)) := (co.tendsto q).comp t
  refine ((lim.comp hφ.tendsto_atTop).atTop_mul_pos (abs_pos.mpr hv) ev.abs).congr' ?_
  filter_upwards with n
  change ‖p (φ n)‖ * |‖p (φ n)‖⁻¹ * p (φ n) v| = _
  rw [abs_mul,abs_inv,abs_norm,← mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (ne _)),one_mul]

end QINilpotent.PaperI.Choices
