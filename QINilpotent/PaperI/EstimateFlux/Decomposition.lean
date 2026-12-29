module

public import QINilpotent.PaperI.EstimateFlux.Kernel

/-! A compactly supported test with vanishing moments is an ordinary
divergence. The new support is chosen before the derivative order. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    (ν : Measure L) [IsAddHaarMeasure ν]

theorem mass_one (e : ExpChart G L) : ∃ ψ : Kernel e, mass ν ψ = 1 := by
  obtain ⟨ψ,_,hs⟩ := mass_test (e := e) (Ω := univ) (a := 0) ν
    (univ_mem (f := 𝓝 0)) (by simp)
  have h : massMap ν ((mass ν ψ)⁻¹ • ψ) = 1 := by
    rw [map_smul]
    exact inv_mul_cancel₀ hs.ne'
  exact ⟨_,h⟩

theorem primitive_size {K : Set L} (hK : IsCompact K) (ψ : Kernel e)
    (s : Supported K ψ) (b : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {φ : Kernel e}, Supported K φ → SmallTest b 1 φ →
      ∀ j, SmallTest b A (primitive ν φ ψ ((finBasis ℝ L).coord j)) := by
  let l := (finBasis ℝ L).coord
  have axes (j) : Continuous (fun x => l j (0-x)) :=
    (l j).toContinuousLinearMap.continuous.comp (continuous_const.sub continuous_id)
  choose c hc using fun j => hK.exists_bound_of_continuousOn (axes j).continuousOn
  obtain ⟨C,hC⟩ := Finite.exists_le c
  obtain ⟨B,_,hB⟩ := exists_smallTest ψ b
  let D := max 0 C
  have hd : 0 ≤ D := le_max_left _ _
  have bound (j) (y) (hy : y ∈ K) : ‖l j (0-y)‖ ≤ D :=
    (hc j y hy).trans ((hC j).trans (le_max_right _ _))
  refine ⟨max 1 (1*D*B*ν.real K + B*D*1*ν.real K),lt_of_lt_of_le one_pos (le_max_left _ _),
    fun {_} hs ha j => ?_⟩
  rw [primitive,sub_eq_add_neg]
  exact ((flow_size ν hK (l j) hB ha hs hd (bound j)).add
    (flow_size ν hK (l j) ha hB s hd (bound j)).neg).mono le_rfl (le_max_right _ _)

/-- The compact divergence estimate in the proof of le:char. -/
theorem ordinary_decomposition (e : ExpChart G L) {K : Set L} (hK : IsCompact K) :
    ∃ K' : Set L, IsCompact K' ∧ ∀ b : ℕ, ∃ A : ℝ, 0 < A ∧
      ∀ {m : ℕ} {φ : Kernel e}, Supported K φ → Cancels ν (m+1) φ → SmallTest b 1 φ →
      ∃ f : Fin (finrank ℝ L) → Kernel e,
        (∀ j, Supported K' (f j) ∧ Cancels ν m (f j) ∧ SmallTest b A (f j)) ∧
        ∑ j, ordinary (finBasis ℝ L j) (f j) = φ := by
  obtain ⟨ψ,hψ⟩ := mass_one ν e
  have k := hK.union (value_compact ψ)
  obtain ⟨r,hr⟩ := k.isBounded.subset_ball 0
  refine ⟨closedBall 0 (2*r),isCompact_closedBall _ _,fun b => ?_⟩
  obtain ⟨A,hA,h⟩ := primitive_size ν k ψ subset_union_right b
  refine ⟨A,hA,fun {_ _} hs hc ha =>
    ⟨fun j => primitive ν _ ψ ((finBasis ℝ L).coord j),?_,primitive_identity hc.mass_eq hψ⟩⟩
  exact fun j => ⟨primitive_support ν (hs.mono (subset_union_left.trans hr))
    (subset_union_right.trans hr) _,hc.primitive _ _,h (hs.mono subset_union_left) ha j⟩

end QINilpotent.PaperI.Estimates
