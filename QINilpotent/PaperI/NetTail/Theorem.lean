module

public import QINilpotent.PaperI.NetTail.Diagonal

/-! Uniform power savings on sets with nets of polynomial cardinality at unit output precision. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : I → ℝ} {a b : ℝ} {x : I → Ω → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {y : I → Ω → E}
    {S : ℕ → ℝ → Set I}

def Nets (r : I → ℝ) (y : I → Ω → E) (S : ℕ → ℝ → Set I) :=
  ∀ n : ℕ, ∃ d : ℕ, ∀ᶠ H : ℝ in atTop, ∃ J : Finset I,
    (J.card : ℝ) ≤ H^d ∧ (∀ j ∈ J, H ≤ r j) ∧
    ∀ i ∈ S n H, H ≤ r i ∧ ∃ j ∈ J, r j ≤ 2 * r i ∧ ∀ ω, dist (y i ω) (y j ω) ≤ 1

theorem net_slack (ha : 0 ≤ a) (hb : a < b) :
    ∀ᶠ R : ℝ in atTop, (2*R)^a + 1 ≤ R^b := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hb)).eventually (eventually_ge_atTop (2^a+1))]
    with R hR h
  have hr := zero_lt_one.trans_le hR
  have t := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hr.le a)
  rw [← Real.rpow_add hr,sub_add_cancel,add_mul,one_mul] at t
  rw [Real.mul_rpow (by norm_num) hr.le]
  exact (add_le_add le_rfl (Real.one_le_rpow hR ha)).trans t

theorem on_nets [IsFiniteMeasure μ] (h : Growth μ r a y) (nets : Nets r y S)
    (pos : 0 < b) (hb : a < b) : Likely μ (fun n H ω => ∀ i ∈ S n H, ‖y i ω‖ ≤ (r i)^b) := by
  obtain ⟨c,hc,cb⟩ := exists_between (max_lt pos hb)
  obtain ⟨cp,ac⟩ := max_lt_iff.mp hc
  obtain ⟨η,he,t⟩ := vector_tail h ac
  obtain ⟨M,hM⟩ := eventually_atTop.1 (net_slack cp.le cb)
  refine ⟨η/2,by positivity,fun n => ?_⟩
  obtain ⟨d,k⟩ := nets n
  filter_upwards [k,t,absorb_power he d,eventually_ge_atTop M,eventually_ge_atTop (0:ℝ)]
    with H hk ht he' hm hp
  obtain ⟨J,card,lower,near⟩ := hk
  refine le_trans (union_tail (T := fun j => {ω | (r j)^c ≤ ‖y j ω‖}) ?_ card
    (fun j hj => ht _ (lower j hj))) he'
  intro ω hω
  by_contra hn
  apply hω
  intro i hi
  obtain ⟨hri,j,hj,hij,kij⟩ := near i hi
  have hl : ‖y j ω‖ ≤ (r j)^c := le_of_not_ge
    fun h => hn (mem_iUnion₂.mpr ⟨j,hj,h⟩)
  have hc' := hl.trans (Real.rpow_le_rpow (hp.trans (lower j hj)) hij cp.le)
  refine le_trans ?_ (hM (r i) (hm.trans hri))
  have hd := dist_triangle (y i ω) (y j ω) 0
  rw [dist_zero_right,dist_zero_right] at hd
  linarith [kij ω]

end QINilpotent.PaperI.Geometry
