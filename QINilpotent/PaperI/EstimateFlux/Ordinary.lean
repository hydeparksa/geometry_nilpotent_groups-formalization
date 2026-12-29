module

public import QINilpotent.PaperI.EstimateFlux.Decomposition
public import QINilpotent.PaperI.EstimateTests.Derivative

/-! Uniformity for a finite collection of high estimates, followed by
integration of first ordinary derivatives. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [MeasurableSpace L]
    {P : (ℕ → Ω → ℝ) → Prop} {ν : Measure L} {m m' : ℕ} {u v : Family e μ}
    {ι : Type*} [Fintype ι] {f : ι → Family e μ}

theorem High.common (h : ∀ i, High P ν (f i)) : ∃ m, ∀ i, Tested P ν m (f i) := by
  choose d hd using h
  obtain ⟨m,hm⟩ := Finite.exists_le d
  exact ⟨m,fun i => (hd i).mono (hm i)⟩

theorem Tested.common (h : ∀ i, Tested P ν m (f i)) {K : Set L} (hK : IsCompact K) :
    ∃ b : ℕ, ∃ B : ι → ℕ → Ω → ℝ, (∀ i, P (B i)) ∧ ∀ i, ∀ φ : Kernel e,
      Supported K φ → Cancels ν m φ → ∀ A : ℝ, 0 < A → SmallTest b A φ →
      ∀ n : ℕ, ∀ᵐ ω ∂μ, |f i n φ ω| ≤ A * B i n ω := by
  choose d B hB hb using fun i => (h i).bound hK
  obtain ⟨b,le⟩ := Finite.exists_le d
  exact ⟨b,B,hB,fun i φ hs hc A hA ha => hb i φ hs hc A hA (ha.mono (le i) le_rfl)⟩

omit [MeasurableSpace Ω] in
theorem Costs.sum (C : Costs P) {B : ι → ℕ → Ω → ℝ} (h : ∀ i, P (B i)) :
    P (fun n ω => ∑ i, B i n ω) := by
  classical
  suffices hh : ∀ s : Finset ι, P (fun n ω => ∑ i ∈ s, B i n ω) from hh _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact C.zero
  | insert j s hj ih => simp only [Finset.sum_insert hj]; exact C.add (h j) ih

theorem Tested.lift_sum (C : Costs P) (h : ∀ i, Tested P ν m (f i))
    (change : ∀ K : Set L, IsCompact K → ∃ K' : Set L, IsCompact K' ∧
      ∀ b : ℕ, ∃ b' : ℕ, ∃ A : ℝ, 0 < A ∧
      ∀ φ : Kernel e, Supported K φ → Cancels ν m' φ → SmallTest b' 1 φ →
        ∃ g : ι → Kernel e,
          (∀ i, Supported K' (g i) ∧ Cancels ν m (g i) ∧ SmallTest b A (g i)) ∧
          ∀ n, u n φ = ∑ i, f i n (g i)) :
    Tested P ν m' u := by
  intro K hK
  obtain ⟨K',hK',change⟩ := change K hK
  obtain ⟨b,B,hB,h⟩ := Tested.common h hK'
  obtain ⟨b',A,hA,k⟩ := change b
  refine ⟨b',_,C.sum (B := fun i n ω => A * B i n ω) (fun i => C.scale (hB i) A),
    fun φ hs hc ha n => ?_⟩
  obtain ⟨g,hg,eq⟩ := k φ hs hc ha
  have hh (i : ι) := h i (g i) (hg i).1 (hg i).2.1 A hA (hg i).2.2 n
  rw [eq]
  filter_upwards [ae_all_iff.mpr hh,Lp.coeFn_finsetSum Finset.univ
    (fun i => f i n (g i))] with ω ho he
  rw [he,Finset.sum_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ho i)

variable [FiniteDimensional ℝ L] [BorelSpace L] [IsAddHaarMeasure ν]

/-- Recover high estimates from high estimates on the ordinary derivatives. -/
theorem High.of_ordinary (C : Costs P)
    (h : ∀ x : L, High P ν (act μ (ordinary x) u)) : High P ν u := by
  let f (j : Fin (finrank ℝ L)) := act μ (ordinary (finBasis ℝ L j)) u
  obtain ⟨m,h⟩ := High.common (f := f) fun j => h _
  refine ⟨m+1,Tested.lift_sum C h fun K hK => ?_⟩
  obtain ⟨K',k,t⟩ := ordinary_decomposition ν e hK
  refine ⟨K',k,fun b => ?_⟩
  obtain ⟨A,hA,g⟩ := t b
  refine ⟨b,A,hA,fun _ hs hc ha => ?_⟩
  obtain ⟨v,hv,eq⟩ := g hs hc ha
  refine ⟨v,hv,fun n => ?_⟩
  rw [← eq,_root_.map_sum]
  rfl

end QINilpotent.PaperI.Estimates
