module

public import QINilpotent.PaperI.EstimateEnergy.TaylorSupport
public import QINilpotent.PaperI.EstimateEnergy.Compression

/-! Polynomial decay after smoothing. One choice of the separation of scales
works simultaneously for all derivative orders and rates of decay. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

private theorem scale_cost {H D r t : ℝ} {a l n s : ℕ} (hH : 0 ≤ H) (hD : 1 ≤ D)
    (hr : 1 ≤ r) (ht : 0 ≤ t) (le : t ≤ D / r^l)
    (exp : 2*a+s ≤ l*n) : H * (r^2)^a * t^n ≤ (H*D^n+1)/r^s := by
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht le n)
    (by positivity : 0 ≤ H * (r^2)^a)).trans
  rw [div_pow, ← mul_div_assoc, ← pow_mul, ← pow_mul]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ = H*D^n * r^(2*a+s) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul (by linarith) (pow_le_pow_right₀ hr exp) (by positivity) (by positivity)

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c) (A : GradedScale e)
    [MeasurableSpace L] (ν : Measure L) [BorelSpace L] [IsFiniteMeasureOnCompacts ν]

include C in
/-- Uniform smallness on the unit ball of a compressed test averaged against
a fixed smoothing kernel. The support bound is independent of the test. -/
theorem averaged_decay (η : Kernel e) :
    ∃ l : ℕ, 0 < l ∧ ∀ b s : ℕ, ∃ m₀ : ℕ, ∃ B : ℝ, 0 < B ∧
    ∀ᶠ r : ℝ in atTop, ∀ hr : 0 < r, ∀ m ≥ m₀, ∀ K : Kernel e,
      Supported (closedBall 0 1) K → Cancels ν m K → SmallTest 0 1 K →
      ∀ x ∈ closedBall (0 : L) (1/2), ∃ ψ : Kernel e,
        value ψ = averaged ν (A.act (r^l)⁻¹) K
          (A.push (inv_pos.mpr (pow_pos hr 2)) (asSchwartz η)) x ∧
        Supported (closedBall 0 1) ψ ∧ SmallTest b (B/r^s) ψ := by
  obtain ⟨d,growth⟩ := eventual_growth A
  obtain ⟨D,hD,lo⟩ := A.contraction
  refine ⟨2*d+1,by omega,fun b s => ?_⟩
  let n := s+2*(A.dim+d*b)
  have exp : 2*(A.dim+d*(n+1+b))+s ≤ (2*d+1)*(n+1) := by
    unfold n
    ring_nf
    omega
  obtain ⟨H,hH,jets⟩ := averaged_jets C A ν η n b
  refine ⟨n+1,H*D^(n+1)+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_pow_atTop (by norm_num : 2≠(0:ℕ))).eventually growth,
    (tendsto_pow_atTop (by omega : 2*d+1≠0)).eventually (eventually_ge_atTop D),
    averaged_support C A ν η (by omega : 0<2*d+1)] with r h1 hi hlarge hs hr m hm K hk hc hb x hx
  let T := A.act (r^(2*d+1))⁻¹
  have bound : ‖T‖ ≤ D / r^(2*d+1) := by
    rw [div_eq_mul_inv]
    exact lo _ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ h1))
  have small : ‖T‖ ≤ 1 := bound.trans (div_le_one_of_le₀ hlarge (by positivity))
  let g := A.push (inv_pos.mpr (pow_pos hr 2)) (asSchwartz η)
  let f := averaged ν T K g x
  have supp : tsupport f ⊆ closedBall 0 1 := hs hr K hk x hx
  have comp : HasCompactSupport f :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) supp
  let ψ : Kernel e := ofChart f (averaged_smooth C ν T hk g x) comp (by simp)
  have eq : value ψ = f := funext fun _ => value_ofChart _ _ _ _
  have payload : Supported (closedBall 0 1) ψ := by rwa [Supported,eq]
  refine ⟨ψ,eq,payload,SmallTest.of_support payload (by positivity) ?_⟩
  intro j hj z hz
  rw [eq]
  have hx' := closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 1) hx
  exact (jets (pow_pos hr 2) (one_le_pow₀ h1) d hi T small K hk (hc.mono hm) hb x hx' j hj z hz).trans
    (scale_cost hH hD h1 (norm_nonneg _) bound exp)

end QINilpotent.PaperI.Estimates.Heat.Energy
