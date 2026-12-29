module

public import QINilpotent.PaperI.ExampleTwist.Contact

/-! Each local formula is a rescaling of the twist on one compact ball. Every derivative of positive order is therefore uniformly bounded. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Twist
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane area)
open Real Metric

theorem scale (r : ℝ) (v : Plane) :
    ∃ n, (R n)⁻¹ • v ∈ closedBall (0:Plane) 3 ∧
      f r =ᶠ[𝓝 v] R n • (fun x => f r ((R n)⁻¹ • x)) := by
  have b (n : ℕ) (h : size n v < 9) : (R n)⁻¹ • v ∈ closedBall (0:Plane) 3 := by
    rw [mem_closedBall_zero_iff,Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
    change ρ _ < 9 at h
    unfold ρ at h
    constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg ((R n)⁻¹ • v).1,
      sq_nonneg ((R n)⁻¹ • v).2]
  rcases local_formula r v with h|⟨n,hv,h⟩
  · obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (ρ v) (by norm_num : (1:ℝ)<16)
    have hh : size n v < 1 := by rw [size_eq,div_lt_one (by positivity)]; exact hn
    refine ⟨n,b n (by linarith),?_⟩
    filter_upwards [h,(continuous_size n).continuousAt.eventually (gt_mem_nhds hh)] with w hw ht
    have hz : (R n)⁻¹ • w ∉ ⋃ i, core i := by
      intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      have hy := hi.1
      rw [size_eq,le_div_iff₀ (by positivity)] at hy
      change ρ ((R n)⁻¹ • w) < 1 at ht
      linarith [one_le_pow₀ (n := i) (by norm_num : (1:ℝ)≤16)]
    simp [f,hw,off_core hz,rot_zero,smul_inv_smul₀ (R_pos n).ne']
  refine ⟨n,b n hv.2,?_⟩
  filter_upwards [h,(band_open n).mem_nhds hv] with w hw hu
  have he : size 0 ((R n)⁻¹ • w) = size n w := by simp [size,R]
  have h₀ : (R n)⁻¹ • w ∈ band 0 := by
    change size 0 _ ∈ Ioo (1:ℝ) 9
    rw [he]
    exact hu
  simp only [f,hw,on_band h₀,Pi.smul_apply,piece,he]
  ext <;> simp [rot] <;> field_simp [(R_pos n).ne']

theorem bounded (r : ℝ) (m : ℕ) :
    ∃ C : ℝ, ∀ v, ‖iteratedFDeriv ℝ (m+1) (f r) v‖ ≤ C := by
  have hf : ContDiff ℝ ((m+1 : ℕ):ℕ∞ω) (f r) := (smooth_f r).of_le (by simp)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Plane) 3).exists_bound_of_continuousOn
    hf.continuous_iteratedFDeriv'.continuousOn
  refine ⟨C,fun v => ?_⟩
  obtain ⟨n,hv,h⟩ := scale r v
  have hg : ContDiff ℝ ((m+1:ℕ):ℕ∞ω) (fun x => f r ((R n)⁻¹ • x)) := by fun_prop
  rw [(h.iteratedFDeriv (𝕜 := ℝ) (m+1)).eq_of_nhds,iteratedFDeriv_const_smul_apply hg.contDiffAt,
    iteratedFDeriv_comp_const_smul _ hf,smul_smul,pow_succ',← mul_assoc,
    mul_inv_cancel₀ (R_pos n).ne',one_mul,norm_smul,norm_pow,Real.norm_of_nonneg (inv_nonneg.mpr (R_pos n).le)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by have := R_pos n; positivity)
    (inv_le_one_of_one_le₀ (R_one n)))).trans (hC _ hv)

end QINilpotent.PaperI.Examples.Twist
