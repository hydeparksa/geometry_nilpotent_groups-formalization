module

public import QINilpotent.PaperI.EstimateFlux.Moments

/-! Subtract the two averaged fluxes. Their convolution terms cancel
and their difference is a compactly supported primitive. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    (ν : Measure L) [IsAddHaarMeasure ν]
    {φ ψ : Kernel e} {p : L → ℂ} {m : ℕ}

omit [BorelSpace L] [IsAddHaarMeasure ν] in
theorem flux_compact (φ ψ : Kernel e) (l : L →ₗ[ℝ] ℝ) :
    HasCompactSupport (flux ν 0 (value φ) (value ψ) l) := by
  obtain ⟨r,h⟩ := ((value_compact φ).isCompact.union (value_compact ψ)).isBounded.subset_ball 0
  exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (flux_support ν (subset_union_left.trans h) (subset_union_right.trans h) l)

noncomputable def flow (φ ψ : Kernel e) (l : L →ₗ[ℝ] ℝ) : Kernel e :=
  ofChart _ (flux_smooth ν (value_smooth φ) (value_smooth ψ) (value_compact ψ) 0 l)
    (flux_compact ν φ ψ l) (by simp)

theorem flow_value (φ ψ : Kernel e) (l : L →ₗ[ℝ] ℝ) :
    value (flow ν φ ψ l) = flux ν 0 (value φ) (value ψ) l :=
  funext (value_ofChart _ _ _)

theorem flow_support {r : ℝ} (h : Supported (ball 0 r) φ) (k : Supported (ball 0 r) ψ)
    (l : L →ₗ[ℝ] ℝ) : Supported (closedBall 0 (2*r)) (flow ν φ ψ l) := by
  unfold Supported
  rw [flow_value]
  exact flux_support ν h k l

theorem flow_size {K : Set L} (hK : IsCompact K) (l : L →ₗ[ℝ] ℝ)
    {A B C : ℝ} {b : ℕ} (a : SmallTest b A φ) (d : SmallTest b B ψ)
    (s : Supported K ψ) (hc : 0 ≤ C) (k : ∀ y ∈ K, ‖l (0-y)‖ ≤ C) :
    SmallTest b (B*C*A*ν.real K) (flow ν φ ψ l) := by
  intro j hj x
  rw [flow_value]
  exact flux_size (value_smooth φ) (value_smooth ψ) hK s l a.nonneg d.nonneg hc
    (a _ hj) d.bound k x

theorem flow_divergence (φ ψ : Kernel e) (x : L) :
    let b := finBasis ℝ L
    value (∑ j, ordinary (b j) (flow ν φ ψ (b.coord j))) x =
      (∫ y, value ψ y * value φ (x+0-y) ∂ν) - mass ν ψ * value φ x := by
  intro b
  rw [value_sum]
  simp_rw [ordinary_value,flow_value]
  exact flux_divergence ν (value_smooth φ) (value_smooth ψ) (value_compact ψ) 0 x

/-- Component of the primitive in the chosen coordinate direction. -/
noncomputable def primitive (φ ψ : Kernel e) (l : L →ₗ[ℝ] ℝ) : Kernel e :=
  flow ν ψ φ l - flow ν φ ψ l

theorem primitive_support {r : ℝ} (h : Supported (ball 0 r) φ) (k : Supported (ball 0 r) ψ)
    (l : L →ₗ[ℝ] ℝ) : Supported (closedBall 0 (2*r)) (primitive ν φ ψ l) := by
  rw [primitive,sub_eq_add_neg]
  exact (flow_support ν k h l).add (flow_support ν h k l).neg

variable {ν}

theorem Cancels.primitive (h : Cancels ν (m+1) φ) (ψ : Kernel e) (l : L →ₗ[ℝ] ℝ) :
    Cancels ν m (Estimates.primitive ν φ ψ l) := by
  apply Cancels.sub
  · intro p hp
    rw [flow_value]
    exact flux_right ν _ h l hp
  · intro p hp
    rw [flow_value]
    exact flux_left ν (h.mono (Nat.le_succ m)) _ l hp

theorem primitive_identity (h : mass ν φ = 0) (k : mass ν ψ = 1) :
    let b := finBasis ℝ L
    ∑ j, ordinary (b j) (primitive ν φ ψ (b.coord j)) = φ := by
  intro b
  simp only [primitive,map_sub,Finset.sum_sub_distrib]
  apply value_ext
  intro x
  change value _ x - value _ x = _
  rw [flow_divergence,flow_divergence,h,k,zero_mul,one_mul]
  have swap := integral_sub_left_eq_self (fun y => value φ y * value ψ (x+0-y)) ν (x+0)
  simp only [sub_sub_cancel,mul_comm (value φ _)] at swap
  have eq : (∫ y, value φ y * value ψ (x+0-y) ∂ν) =
      ∫ y, value ψ y * value φ (x+0-y) ∂ν := by
    simpa only [mul_comm (value φ _)] using swap.symm
  rw [eq]
  abel

end QINilpotent.PaperI.Estimates
