module

public import QINilpotent.PaperI.EstimateHeat.Word

/-! Heat inversion by taking sufficiently many right derivatives. One
choice of the word length controls the residual moments and both
geometric tails, independently of the test support. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

namespace Heat
open Operator Scaling
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (A : GradedScale e)
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]
    {q : ℝ} (hq : 1 < q) {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ι κ : Type*} {W : Raw L Ω} {z : Ω → ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {u : Family e μ}
    (H : Stratified e δ i c) (v : Basis ι ℝ V)
    {a : ι → ℕ} (ha : ∀ j, 0 < a j) (hv : ∀ j r, A.act r (i (v j)) = r^a j • i (v j))
    {α : ℝ}

include ha hv

theorem long_words (hd : 0 < d)
    {Y : Ω → κ → L} {P : Operator κ}
    (O : ∀ ω, Octave A ν (onS H.central (Y ω) P) hq)
    (hom : ∀ ω, HomogeneousS A d (onS H.central (Y ω) P))
    (hz : PolyMoments μ z)
    (hg : Rapid z (fun ω => ((O ω).primitive : L → ℝ)))
    (hα : 0 < α) (scale : ExactScale A hq α W) (order : FixedOrder μ W)
    (res : RawHigh e μ (Square μ) ν (applied H.central Y P W)) :
    ∃ N : ℕ, ∀ l : List ι, l.length = N →
      RawTested e μ (Square μ) ν 0 (pre (rightW H.central (i ∘ v) l) W) := by
  obtain ⟨m,hm⟩ := res
  obtain ⟨n,ho⟩ := order
  obtain ⟨D,hD,growth⟩ := push_growth A hq n
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max D α) hq
  let N := max (c*(m-1)+1) k
  refine ⟨N,?_⟩
  intro l hl
  have large := hk.trans_le (pow_le_pow_right₀ hq.le
    ((le_max_right _ _).trans (hl.symm.le.trans (length_le_degree ha l))))
  have hD' := (le_max_left _ _).trans_lt large
  have hα' := (le_max_right _ _).trans_lt large
  let β := α / q^d / q^degree a l
  have hp := zero_lt_one.trans hq
  have hβ : 0 ≤ β := by unfold β; positivity
  have le : q^d * β < 1 := by
    calc
      _ = α / q^degree a l := by unfold β; field_simp
      _ < 1 := (div_lt_one (pow_pos hp _)).mpr hα'
  have small : β < 1 := (le_mul_of_one_le_left hβ (one_le_pow₀ hq.le)).trans_lt le
  have scale' : ExactScale A hq β
      (pre (rightW H.central (i ∘ v) l) (applied H.central Y P W)) :=
    (scale.operator hom).word H.central (X := i ∘ v) hv l
  have residual := hm.right (i ∘ v) l H (squareCosts μ)
    ((le_max_left _ _).trans hl.ge)
  exact invert_word H.central A ν hq δ hd (X := i ∘ v) hv O hom hz hg l hβ le scale'
    (residual.schwartz scale' hβ small) (m := n) ho hD growth hD'

theorem invert (hd : 0 < d)
    {Y : Ω → κ → L} {P : Operator κ}
    (O : ∀ ω, Octave A ν (onS H.central (Y ω) P) hq)
    (hom : ∀ ω, HomogeneousS A d (onS H.central (Y ω) P))
    (hz : PolyMoments μ z)
    (hg : Rapid z (fun ω => ((O ω).primitive : L → ℝ)))
    (hα : 0 < α) (scale : ExactScale A hq α W) (order : FixedOrder μ W)
    (hu : Realised u W)
    (res : RawHigh e μ (Square μ) ν (applied H.central Y P W)) : High (Square μ) ν u := by
  obtain ⟨N,h⟩ := long_words A ν hq H v ha hv hd O hom hz hg hα scale order res
  exact hu.recover H (squareCosts μ) v (m := N) h

/-- The non-random operator case of heat inversion. -/
theorem of_solution {P : Operator ι} (hd : 0 < d)
    (hp : Weighted a d P) (hs : adj P = P)
    (S : Solution A ν (onS H.central (i ∘ v) P) d)
    (hα : 0 < α) (scale : ExactScale A hq α W) (order : FixedOrder μ W)
    (hu : Realised u W)
    (res : High (Square μ) ν (onD H.central.smooth (i ∘ v) μ P u)) :
    High (Square μ) ν u := by
  obtain ⟨O⟩ := S.octave H.central hq
  have rh := res.raw (onD_realised H.central (i ∘ v) hu P)
  rw [hs] at rh
  exact invert A ν hq H v ha hv hd (P := P) (Y := fun _ => i ∘ v) (fun _ => O)
    (fun _ => hp.homogeneous H.central (i ∘ v) A hv)
    (PolyMoments.const (0 : ℝ)) (Rapid.constant _ _) hα scale order hu rh

end Heat

end QINilpotent.PaperI.Estimates
