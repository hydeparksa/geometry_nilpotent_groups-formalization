module

public import QINilpotent.PaperI.EstimateTests.High
public import QINilpotent.PaperI.EstimateTests.Size

/-! The high estimates form a real subspace. The same proof applies to
both majorant conditions in §3. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [MeasurableSpace L]
    {P : (ℕ → Ω → ℝ) → Prop} {ν : Measure L} {m m' : ℕ} {u v : Family e μ}

/-- The closure properties needed for finite differential systems. -/
structure Costs {Ω : Type*} (P : (ℕ → Ω → ℝ) → Prop) : Prop where
  zero : P 0
  add : ∀ {A B}, P A → P B → P (A + B)
  scale : ∀ {A}, P A → ∀ c : ℝ, P (fun n ω => c * A n ω)

theorem Tested.bound (h : Tested P ν m u) {K : Set L} (hK : IsCompact K) :
    ∃ b : ℕ, ∃ B, P B ∧ ∀ φ : Kernel e, Supported K φ → Cancels ν m φ →
      ∀ A : ℝ, 0 < A → SmallTest b A φ → ∀ n : ℕ, ∀ᵐ ω ∂μ, |u n φ ω| ≤ A * B n ω := by
  obtain ⟨b,B,hB,h⟩ := h K hK
  refine ⟨b,B,hB,fun φ hs hc A hA ha n => ?_⟩
  have hh := h _ (hs.smul A⁻¹) (hc.smul A⁻¹) (ha.scale hA) n
  rw [map_smul] at hh
  filter_upwards [hh,Lp.coeFn_smul A⁻¹ (u n φ)] with ω hω eq
  rw [eq,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hA)] at hω
  exact (inv_mul_le_iff₀ hA).mp hω

variable (C : Costs P)
include C

theorem Tested.zero (ν : Measure L) (m : ℕ) : Tested P ν m (0 : Family e μ) := by
  refine fun K _ => ⟨0,0,C.zero,fun φ _ _ _ n => ?_⟩
  filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω eq
  change |(0 : Lp ℝ 2 μ) ω| ≤ 0
  rw [eq,Pi.zero_apply,abs_zero]

theorem Tested.add (h : Tested P ν m u) (k : Tested P ν m v) : Tested P ν m (u+v) := by
  intro K hK
  obtain ⟨b,B,hB,h⟩ := h K hK
  obtain ⟨d,D,hD,k⟩ := k K hK
  refine ⟨max b d,B+D,C.add hB hD,fun φ hs hc ha n => ?_⟩
  filter_upwards [h φ hs hc (ha.mono (le_max_left _ _) le_rfl) n,
    k φ hs hc (ha.mono (le_max_right _ _) le_rfl) n,Lp.coeFn_add (u n φ) (v n φ)] with ω a b eq
  change |(u n φ + v n φ) ω| ≤ B n ω + D n ω
  rw [eq,Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add a b)

theorem Tested.smul (h : Tested P ν m u) (c : ℝ) : Tested P ν m (c • u) := by
  intro K hK
  obtain ⟨b,B,hB,h⟩ := h K hK
  refine ⟨b,_,C.scale hB |c|,fun φ hs hc ha n => ?_⟩
  filter_upwards [h φ hs hc ha n,Lp.coeFn_smul c (u n φ)] with ω a eq
  change |(c • u n φ) ω| ≤ |c| * B n ω
  rw [eq,Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left a (abs_nonneg _)

theorem Tested.sub (h : Tested P ν m u) (k : Tested P ν m v) : Tested P ν m (u-v) := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ v]
  exact h.add C (k.smul C _)

theorem High.zero (ν : Measure L) : High P ν (0 : Family e μ) :=
  (Tested.zero C ν 0).high

theorem High.add (h : High P ν u) (k : High P ν v) : High P ν (u+v) := by
  obtain ⟨m,h⟩ := h
  obtain ⟨d,k⟩ := k
  exact ((h.mono (le_max_left m d)).add C (k.mono (le_max_right _ _))).high

theorem High.smul (h : High P ν u) (c : ℝ) : High P ν (c • u) := by
  obtain ⟨_,h⟩ := h
  exact (h.smul C c).high

theorem High.neg (h : High P ν u) : High P ν (-u) := by
  rw [← neg_one_smul ℝ u]
  exact h.smul C _

theorem High.sub (h : High P ν u) (k : High P ν v) : High P ν (u-v) := by
  rw [sub_eq_add_neg]
  exact h.add C (k.neg C)

theorem High.sum {ι : Type*} (s : Finset ι) {x : ι → Family e μ}
    (h : ∀ i ∈ s, High P ν (x i)) : High P ν (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero C _
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add C
      (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

/-- Transport through a uniformly bounded family of transformations of tests.
The transformed test need not be unique. -/
theorem Tested.transport (h : Tested P ν m u)
    (change : ∀ K : Set L, IsCompact K → ∃ K' : Set L, IsCompact K' ∧
      ∀ b : ℕ, ∃ b' : ℕ, ∃ A : ℝ, 0 < A ∧
      ∀ φ : Kernel e, Supported K φ → Cancels ν m' φ → SmallTest b' 1 φ →
        ∃ ψ : Kernel e, Supported K' ψ ∧ Cancels ν m ψ ∧ SmallTest b A ψ ∧
          ∀ n, v n φ = u n ψ) :
    Tested P ν m' v := by
  intro K hK
  obtain ⟨K',hK',change⟩ := change K hK
  obtain ⟨b,B,hB,h⟩ := h.bound hK'
  obtain ⟨b',A,hA,k⟩ := change b
  refine ⟨b',_,C.scale hB A,fun φ hs hc ha n => ?_⟩
  obtain ⟨ψ,hs',hc',ha',eq⟩ := k φ hs hc ha
  rw [eq]
  exact h ψ hs' hc' A hA ha' n

omit C in
def highSpace (e : ExpChart G L) (μ : Measure Ω) (ν : Measure L) (C : Costs P) :
    Submodule ℝ (Family e μ) where
  carrier := {u | High P ν u}
  zero_mem' := High.zero C _
  add_mem' := fun hx hy => High.add C hx hy
  smul_mem' := fun r _ hx => High.smul C hx r

end QINilpotent.PaperI.Estimates
