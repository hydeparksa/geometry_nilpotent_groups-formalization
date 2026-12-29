module

public import QINilpotent.PaperI.EstimateHeat.Primitive
public import QINilpotent.PaperI.EstimateRapid.Bounded
public import QINilpotent.PaperI.EstimateRaw.Order

/-! Decay of the terminal term. Each extra right derivative gains its
actual weight, whereas the fixed Schwartz order costs only a single
geometric rate independent of the word. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

namespace Heat

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    (A : GradedScale e)
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]

def OrderAt {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    (m : ℕ) (u : 𝓢(L, ℝ) →L[ℝ] ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : 𝓢(L, ℝ), ∀ B : ℝ, 0 < B →
    JetBound m B f → |u f| ≤ C * B

variable {q : ℝ} (hq : 1 < q) {m : ℕ} {u : 𝓢(L, ℝ) →L[ℝ] ℝ}

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] [MeasurableSpace L] [BorelSpace L] in
theorem scaled_tail {b : ℕ} (h : OrderAt m u) {D : ℝ} (hD : 1 ≤ D)
    (growth : ∀ j : ℕ, ∀ {f : 𝓢(L, ℝ)} {B : ℝ}, JetBound m B f →
      JetBound m (D^j * B) (A.push (pow_pos (zero_lt_one.trans hq) j) f))
    (le : D < q^b) {s : ℕ → 𝓢(L, ℝ)}
    (hs : Rapid (fun _ : ℕ => 0) (fun j => (s j : L → ℝ))) :
    Tendsto (fun j : ℕ => ((q^j)^b)⁻¹ * u (A.push (pow_pos (zero_lt_one.trans hq) j) (s j)))
      atTop (𝓝 0) := by
  obtain ⟨B,hB,hu⟩ := h
  obtain ⟨k,hk⟩ := hs.box m
  simp only [abs_zero,add_zero] at hk
  have qpos := zero_lt_one.trans hq
  have hd : D / q^b < 1 := (div_lt_one (pow_pos qpos _)).mpr le
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hd).const_mul (B * 2^k)
  rw [mul_zero] at hz
  apply squeeze_zero_norm' _ hz
  refine Eventually.of_forall fun j => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity)]
  have he := hu _ _ (by positivity : 0 < D^j * (2:ℝ)^k) (growth j (hk j))
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ((q^j)^b)⁻¹)).trans ?_
  rw [div_pow,← pow_mul q b j,Nat.mul_comm b j,pow_mul,div_eq_mul_inv]
  exact le_of_eq (by ring)

theorem tail (h : OrderAt m u) {D : ℝ} (hD : 1 ≤ D)
    (growth : ∀ j : ℕ, ∀ {f : 𝓢(L, ℝ)} {B : ℝ}, JetBound m B f →
      JetBound m (D^j * B) (A.push (pow_pos (zero_lt_one.trans hq) j) f))
    {ι : Type*} {X : ι → L} {a : ι → ℕ}
    (hX : ∀ i r, A.act r (X i) = r^a i • X i)
    (w : List ι) (le : D < q^degree a w) (f g : 𝓢(L, ℝ)) :
    Tendsto (fun j : ℕ => u (rightW C X w
      (convS C ν f (A.push (pow_pos (zero_lt_one.trans hq) j) g)))) atTop (𝓝 0) := by
  let s (j : ℕ) := sweep C A ν true (q^j)⁻¹ f g
  have hs : Rapid (fun _ : ℕ => 0) (fun j => (s j : L → ℝ)) :=
    rapid_sweep C A ν true (f := fun _ => f) (g := fun _ => g)
      (Rapid.constant _ _) (Rapid.constant _ _) _
  have t := scaled_tail A hq h hD growth le
    (s := fun j => rightW C X w (s j)) (hs.clm (f := s) (rightW C X w))
  refine t.congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [conv_large C A ν (pow_pos (zero_lt_one.trans hq) j) (one_le_pow₀ hq.le),
    rightW_push C A hX,map_smul,smul_eq_mul]

end Heat

end QINilpotent.PaperI.Estimates
