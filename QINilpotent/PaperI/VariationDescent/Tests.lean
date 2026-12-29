module

public import QINilpotent.PaperI.VariationDescent.Difference

/-! Only three kinds of projected tests survive in the limiting argument. The first two test equality of endpoints. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

variable (U : Substitution H)
variable {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι) (q : L →ₗ[ℝ] Z)
    {r t : ℕ → ℝ} {l : Ultrafilter ℕ}

noncomputable def measure₂ (r t ε : ℝ) (F : G → V) (w w' : List V) (v : V) :=
  project U f q r t (ε⁻¹ • (H.truncation.w (travel H F w) v - H.truncation.w (travel H F w') v))

noncomputable def measure₃ (r t ε : ℝ) (F : G → V) (w : List V) :=
  project U f q r t (ε⁻¹ • H.truncation.z (travel H F w))

structure Tests (l : Ultrafilter ℕ) (r t ε : ℕ → ℝ) (F : ℕ → G → V) : Prop where
  middle : ∀ {w w' : List V}, wordPoint H w = wordPoint H w' → ∀ v,
    Tendsto (fun n => measure₂ U f q (r n) (t n) (ε n) (F n) w w' v) (l : Filter ℕ) (𝓝 0)
  top : ∀ {w w' : List V}, wordPoint H w = wordPoint H w' →
    Tendsto (fun n => measure₃ U f q (r n) (t n) (ε n) (F n) w -
      measure₃ U f q (r n) (t n) (ε n) (F n) w') (l : Filter ℕ) (𝓝 0)
  above : ∀ {a b d : ℚ} {x y z : V} {w : List V},
    x ∈ f.layer a → y ∈ f.layer b → z ∈ f.layer d → 2 < a+b+d →
    wordPoint H w = e.exp (H.tensor.T x y z) →
    Tendsto (fun n => measure₃ U f q (r n) (t n) (ε n) (F n) w) (l : Filter ℕ) (𝓝 0)

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem eval_limit {a : ℕ → V →L[ℝ] L} {v : ℕ → V} {b : V →L[ℝ] L} {x : V}
    (h : Tendsto a (l : Filter ℕ) (𝓝 b)) (g : Tendsto v (l : Filter ℕ) (𝓝 x)) :
    Tendsto (fun n => a n (v n)) (l : Filter ℕ) (𝓝 (b x)) := by
  have hc : Continuous (fun p : (V →L[ℝ] L) × V => p.1 p.2) := by fun_prop
  exact (hc.tendsto _).comp (h.prodMk_nhds g)

end QINilpotent.PaperI.Geometry.Variation
