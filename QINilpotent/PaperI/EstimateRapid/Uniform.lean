module

public import QINilpotent.PaperI.EstimateRapid.Schwartz

/-! Extraction of a finite compact test norm from bounds on Schwartz
families. The degree in the auxiliary parameter is uniform in the test. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {K : Set L} {φ : Kernel e} {m : ℕ}

/-- A compact test as a Schwartz function in logarithmic coordinates. -/
noncomputable def asSchwartz (φ : Kernel e) : 𝓢(L, ℝ) :=
  (value_compact φ).toSchwartzMap (value_smooth φ)

theorem asSchwartz_apply (φ : Kernel e) (x : L) : asSchwartz φ x = value φ x := rfl

theorem asSchwartz_smul (t : ℝ) (φ : Kernel e) : asSchwartz (t • φ) = t • asSchwartz φ := by
  ext
  rfl

theorem asSchwartz_add (ψ φ : Kernel e) :
    asSchwartz (ψ + φ) = asSchwartz ψ + asSchwartz φ := by
  ext
  rfl

theorem rapid_sequence (hK : IsCompact K) {s : ℕ → Kernel e}
    (hs : ∀ i, Supported K (s i)) (small : ∀ i, SmallTest i 1 (s i)) :
    Rapid (fun _ => 0) (fun i => value (s i)) := by
  apply Rapid.of_bound (fun i => value_smooth _)
  intro k n
  choose D hD b using fun i => exists_smallTest (s i) n
  obtain ⟨C,hC⟩ := ((Set.finite_Iic n).image D).bddAbove
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  refine ⟨0,(1+|B|)^k * max 1 C,fun i x => ?_⟩
  rw [pow_zero,mul_one]
  by_cases hx : x ∈ K
  · have le : ‖x‖ ≤ |B| := (hB x hx).trans (le_abs_self B)
    apply mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right le _) _)
      _ (norm_nonneg _) (by positivity)
    rcases le_total n i with hi|hi
    · exact (small i n hi x).trans (le_max_left _ _)
    · exact (b i n le_rfl x).trans
        ((hC (Set.mem_image_of_mem _ hi)).trans (le_max_right _ _))
  rw [image_eq_zero_of_notMem_tsupport (fun m => hx (hs i
    (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) n m))),norm_zero,mul_zero]
  positivity

theorem uniform_test {I : Type*} (z : I → ℝ) (F : I → Kernel e → L → ℝ)
    (hK : IsCompact K) (m : ℕ)
    (h : ∀ (i : ℕ → I) (s : ℕ → Kernel e), Rapid (fun _ => 0) (fun j => value (s j)) →
      Rapid (fun j => z (i j)) (fun j => F (i j) (s j))) :
    ∃ b : ℕ, ∀ i φ, Supported K φ → SmallTest b 1 φ →
      JetBound m ((2+|z i|)^b) (F i φ) := by
  by_contra! hbad
  choose i s hs small bad using hbad
  obtain ⟨b,hb⟩ := (h i s (rapid_sequence hK hs small)).box m
  exact bad b (hb b)

end QINilpotent.PaperI.Estimates
