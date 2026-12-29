module

public import QINilpotent.PaperI.MovingCone.Limit
public import QINilpotent.PaperI.HullEndpoint.Theorem

/-! The closed hull of all translates of the smoothings contains maps with the prescribed cone limit. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

attribute [local instance] gradedMetric graded_left
  Submodule.isClosed_of_finiteDimensional homogeneousQuotient isometric_quotient

variable {P Q} (Φ : Identification P Q)
    {R : ℕ → ℝ} (hr : Tendsto R atTop atTop) {F : ℕ → G → H}

open Hull

variable {Φ}
include hr

theorem logAt_bounded {a : ℕ → H} {K : Set H} (hK : IsCompact K) (ha : ∀ n, a n ∈ K) :
    Tendsto (fun n => logAt Q (R n) (a n)) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    ((gauge_cont Q).comp d.exp.symm.continuous).continuousOn
  have ht := hr.inv_tendsto_atTop.mul_const B
  rw [zero_mul] at ht
  apply gauge_tendsto_zero Q
  refine squeeze_zero' (.of_forall fun _ => Geometry.gauge_nonneg _ _) ?_ ht
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with n hn
  have h := hB _ (ha n)
  rw [Real.norm_eq_abs,Function.comp_apply,abs_of_nonneg (Geometry.gauge_nonneg _ _)] at h
  simp only [logAt,gauge_dil Q (inv_pos.mpr hn),Pi.inv_apply]
  exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hn.le)

theorem ConeLimit.replace (lim : ConeLimit Φ R F) (base : ∀ n, F n 1 = 1)
    {K : Set H} (hK : IsCompact K) {U : ℕ → G → H}
    (hu : ∀ n g, (F n g)⁻¹ * U n g ∈ K ∧ (U n g)⁻¹ * F n g ∈ K) :
    ConeLimit Φ R (fun n => rebased (U n) 1) := by
  intro x a hx
  have h₀ : ∀ n, (U n 1)⁻¹ ∈ K := fun n => by simpa [base] using (hu n 1).2
  have ht := logAt_mul_limit Q hr (logAt_bounded (Q := Q) hr hK h₀)
    (logAt_mul_limit Q hr (lim x a hx)
      (logAt_bounded (Q := Q) hr hK (fun n => (hu n (x n)).1)))
  rw [Q.prod_right,Q.prod_left] at ht
  refine ht.congr' (.of_forall fun n => ?_)
  simp only [rebased,one_mul,mul_inv_cancel_left]

variable {B : Set G} {T : Set H} {K : ℕ}
    (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1:G)) (r₀ : IsCompact T) (r₁ : T ∈ 𝓝 (1:H))

include b₀ b₁ r₀ r₁ in
theorem PointwiseLimit.hull (lim : PointwiseLimit Φ R F) (h : ∀ n, WordQI B T K (F n)) :
    ∃ (A : Family e d B T) (U : ℕ → G → H),
      (∀ n, U n ∈ A.carrier) ∧ ConeLimit Φ R U ∧
      A.carrier = closure {f | ∃ n g, f = rebased (U n) g} := by
  obtain ⟨a,_,_,cmp⟩ := comparison P Q b₀ b₁ r₀ r₁ K
  have hlim := lim.cone hr (A := a) (fun n => (cmp _ (h n)).upper)
  obtain ⟨A,J,U,hu,hA⟩ := regular_family C.smooth D.smooth b₀ b₁ r₀ r₁ F h
  refine ⟨A,fun n => rebased (U n) 1,fun n => ?_,
    hlim.replace hr (fun n => (h n).based) (Window.compact_power r₀ J) hu,?_⟩
  · rw [hA]
    exact subset_closure ⟨n,1,rfl⟩
  · simp only [rebase_twice,one_mul,hA]

end QINilpotent.PaperI.Moving
