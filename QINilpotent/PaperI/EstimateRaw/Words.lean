module

public import QINilpotent.PaperI.EstimateRaw.Basic

/-! Long right derivatives remove the moment requirement in compact tests.
The argument has no dependence on the dilation weights. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace L] {ν : Measure L} {P : (ℕ → Ω → ℝ) → Prop}
    {m : ℕ} {u : Family e μ}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G}
    {ι : Type*} {W : Raw L Ω}

noncomputable def pre (T : 𝓢(L, ℝ) →L[ℝ] 𝓢(L, ℝ)) (W : Raw L Ω) : Raw L Ω :=
  fun n ω => (W n ω).comp T

omit [MeasurableSpace Ω] [MeasurableSpace L] [FiniteDimensional ℝ L] in
theorem pre_apply (T : 𝓢(L, ℝ) →L[ℝ] 𝓢(L, ℝ)) (W : Raw L Ω)
    (n : ℕ) (ω : Ω) (f : 𝓢(L, ℝ)) :
    pre T W n ω f = W n ω (T f) := rfl

variable (C : CentralFiltration e c) (X : ι → L) (w : List ι)

omit [MeasurableSpace L] in
theorem Realised.right (h : Realised u W) :
    Realised (act μ (rightK C.smooth X w) u) (pre (rightW C X w) W) := by
  intro n φ
  rw [act_apply]
  simp only [pre_apply,rightW_test]
  exact h n _

variable [BorelSpace L] [IsAddHaarMeasure ν]
    (H : Stratified e δ i c) (cost : Costs P)

include cost

theorem RawTested.right (h : RawTested e μ P ν m W) (le : c*(m-1)+1 ≤ w.length) :
    RawTested e μ P ν 0 (pre (rightW H.central X w) W) := by
  intro K hK
  obtain ⟨b,B,hB,f⟩ := h.bound hK
  obtain ⟨D,hD,t⟩ := rightK_size (stratifiedLaw H) X w hK b
  refine ⟨b+w.length,_,cost.scale hB D,?_⟩
  filter_upwards [f] with ω hω
  intro n φ hs _ ha
  rw [pre_apply,rightW_test]
  exact hω n _ (hs.rightK (stratifiedLaw H) X w) (rightK_cancels H X w le φ) D hD
    (by simpa only [mul_one] using t hs ha)

theorem Realised.recover (h : Realised u W) (v : Basis ι ℝ V)
    (t : ∀ l : List ι, l.length = m →
      RawTested e μ P ν 0 (pre (rightW H.central (i ∘ v) l) W)) :
    High P ν u := by
  apply High.of_right_words cost H v (m := m)
  intro l hl
  exact ((t l hl).weak (h.right H.central (i ∘ v) l)).high

end QINilpotent.PaperI.Estimates
