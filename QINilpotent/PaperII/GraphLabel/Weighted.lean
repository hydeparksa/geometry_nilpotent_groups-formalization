module

public import QINilpotent.PaperII.GraphLabel.Quotient

/-! Apply mult:leaf to each quotient map. The label test is a
function of its image plane and the omitted-direction forms come
from the first coordinate. -/
@[expose] public section
namespace QINilpotent.PaperII.GraphLabel
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open LocalWeights OrbitForms

variable {W S : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {d : ℕ} {u : Basis (Fin (d+1)) ℝ W} {i j : Fin (d+1)}
    {D F : W →L[ℝ] S} {X : Submodule ℝ (W →L[ℝ] S)} {K : Set (W →L[ℝ] S)}
    {w z : W} {y : S}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    {h : E → W} {g : E → S} {k l : ℝ≥0} {x : E} {A : E →L[ℝ] W} {B : E →L[ℝ] S}

noncomputable def label (h : E → W) (g : E → S) (x : E) :=
  read (fderiv ℝ h x) (fderiv ℝ g x)

def Valid (μ : Measure E) (X : Submodule ℝ (W →L[ℝ] S)) (h : E → W) (g : E → S) : Prop :=
  ∀ᵐ z ∂μ, Function.Bijective (fderiv ℝ h z) ∧ label h g z ∈ X

omit [IsAddHaarMeasure μ] in
theorem event (h : E → W) (g : E → S) (n : finrank ℝ E = finrank ℝ W) (c : IsCompact K) :
    MeasurableSet (label h g ⁻¹' K) :=
  (measurable n c).preimage ((measurable_fderiv ℝ h).prodMk (measurable_fderiv ℝ g))

noncomputable def cut (X : Submodule ℝ (W →L[ℝ] S)) (u : Basis (Fin (d+1)) ℝ W) (i)
    (h : E → W) (g : E → S) (x : E) := (drop u i (h x),reduce X (u i) (g x))

theorem differential (p : LipschitzWith k h) (q : LipschitzWith l g)
    (X : Submodule ℝ (W →L[ℝ] S)) (u : Basis (Fin (d+1)) ℝ W) (i) :
    ∀ᵐ x ∂μ, fderiv ℝ (cut X u i h g) x = project X u i (fderiv ℝ h x) (fderiv ℝ g x) := by
  filter_upwards [p.ae_differentiableAt,q.ae_differentiableAt] with x a b
  exact (((drop u i).hasFDerivAt.comp x a.hasFDerivAt).prodMk
    ((reduce X (u i)).hasFDerivAt.comp x b.hasFDerivAt)).fderiv

theorem single (p : LipschitzWith k h) (q : LipschitzWith l g)
    (n : finrank ℝ E = d+1) (t : Valid μ X h g) (f : Kernel X (u i)) (c : IsCompact K)
    (α : Form W d) :
    weakClosed μ (fun z => (label h g ⁻¹' K).indicator (1 : E → ℝ) z •
      (α.compContinuousLinearMap (drop u i)).compContinuousLinearMap (fderiv ℝ h z)) := by
  let : MeasurableSpace W := borel W
  have : BorelSpace W := ⟨rfl⟩
  let : MeasurableSpace S := borel S
  have : BorelSpace S := ⟨rfl⟩
  let F := cut X u i h g
  have m : ∀ᵐ z ∂μ, finrank ℝ (Leaf.plane F z) ≤ d := by
    filter_upwards [t,differential p q X u i] with z a b
    change finrank ℝ (fderiv ℝ (cut X u i h g) z).toLinearMap.range ≤ d
    rw [b]
    exact rank (represents a.1 _) a.1.2 a.2 u i n
  have y := ((drop u i).lipschitzWith.comp p).prodMk ((reduce X (u i)).lipschitzWith.comp q)
  let β := α.compContinuousLinearMap (ContinuousLinearMap.fst ℝ W S)
  have w := mult_leaf_one y m (weight X (u i) c _) β
  intro χ a b v
  refine Eq.trans (integral_congr_ae ?_) (w χ a b v)
  filter_upwards [t,differential p q X u i] with z l e
  have r : test X (u i) K (Leaf.plane F z) = (label h g ⁻¹' K).indicator (1 : E → ℝ) z := by
    have s : Matches X (u i) K (Leaf.plane F z) ↔ label h g z ∈ K := by
      unfold Leaf.plane F
      rw [e]
      exact quotient (represents l.1 _) l.1.2 l.2 f
    by_cases b : label h g z ∈ K
    · exact (indicator_of_mem (show Leaf.plane F z ∈ {U | Matches X (u i) K U}
        from s.mpr b) (1 : Submodule ℝ (W × S) → ℝ)).trans
        (indicator_of_mem (show z ∈ label h g ⁻¹' K from b) (1 : E → ℝ)).symm
    exact (indicator_of_notMem (show Leaf.plane F z ∉ {U | Matches X (u i) K U}
      from mt s.mp b) (1 : Submodule ℝ (W × S) → ℝ)).trans
      (indicator_of_notMem (show z ∉ label h g ⁻¹' K from b) (1 : E → ℝ)).symm
  have z' : Leaf.pull F (fun _ => β) z =
      (α.compContinuousLinearMap (drop u i)).compContinuousLinearMap (fderiv ℝ h z) := by
    unfold Leaf.pull F
    rw [e]
    rfl
  change _ = wedge _ (Leaf.weighted F (test X (u i) K) β z) v
  rw [Leaf.weighted,z',r]

end QINilpotent.PaperII.GraphLabel
