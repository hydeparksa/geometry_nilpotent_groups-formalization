module

public import QINilpotent.PaperI.NetTail.Moment

/-! A single scalar majorant suffices for all coordinates of a finite-dimensional test. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : I → ℝ} {a b : ℝ} {x : I → Ω → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {y : I → Ω → E}

theorem power_absolute (h : WithPower μ r a x) :
    WithPower μ r a (fun i ω => ‖x i ω‖) := by
  obtain ⟨K,hK,k⟩ := h.estimate
  refine ⟨fun i p hp => (h.all i p hp).norm,K,hK,fun i R hR hi p hp ht => ?_⟩
  rw [lpNorm_norm (h.all i).meas]
  exact k i R hR hi p hp ht

theorem scalar_majorant (h : Growth μ r a y) :
    ∃ f, WithPower μ r a f ∧ ∀ i ω, ‖y i ω‖ ≤ f i ω := by
  let e := finBasis ℝ E
  let t := fun k i ω => ‖e k‖ * ‖e.coord k (y i ω)‖
  refine ⟨fun i ω => ∑ k, t k i ω,WithPower.sum _ (x := t) fun k _ =>
    (power_absolute (h (e.coord k))).scale _,fun i ω => ?_⟩
  have he : ∑ k, e.coord k (y i ω) • e k = y i ω := e.sum_repr _
  conv => lhs; rw [← he]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
    rw [norm_smul,mul_comm])

theorem vector_tail [IsFiniteMeasure μ] (h : Growth μ r a y) (hb : a < b) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ H : ℝ in atTop,
      ∀ i, H ≤ r i → μ.real {ω | (r i)^b ≤ ‖y i ω‖} ≤ Real.exp (-(H^η)) := by
  obtain ⟨f,hf,le⟩ := scalar_majorant h
  obtain ⟨η,he,t⟩ := scalar_tail hf hb
  refine ⟨η,he,?_⟩
  filter_upwards [t] with H hH i hi
  refine le_trans (measureReal_mono ?_) (hH i hi)
  exact fun ω hw => le_trans hw ((le i ω).trans (le_abs_self _))

end QINilpotent.PaperI.Geometry
