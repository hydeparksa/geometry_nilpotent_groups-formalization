module

public import QINilpotent.PaperII.LocalWeights.Law

/-! The local countability criterion for graph labels in mult:projection.
Compact subsets of the label space suffice for all the tests. -/
@[expose] public section
namespace QINilpotent.PaperII.LocalWeights
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {h : E → W} {k : ℝ≥0} {x : E} {y : W} {r R : ℝ} {a b χ : E → ℝ} {φ ψ : W → ℝ}
variable {η : ContDiffBump x} {C : ℝ}
variable {d : ℕ} {u : Basis (Fin (d+1)) ℝ W} {v : Basis (Fin (d+1)) ℝ E}
    {α : Form W d} {L : E →L[ℝ] W}
variable {X : Type*} [MetricSpace X] {g : E → X} {K : Set X}

omit [MeasurableSpace E] [BorelSpace E] in
theorem nonzero (v : Basis (Fin (d+1)) ℝ E) (u : Basis (Fin (d+1)) ℝ W)
    (j : Function.Injective L) : volumeForm u (L ∘ v) ≠ 0 := by
  obtain ⟨A,t⟩ := L.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr j)
  let α := (volumeForm v).compContinuousLinearMap A.toContinuousLinearMap
  have e : α (L ∘ v) = 1 := by
    have r : A.toContinuousLinearMap ∘ (L ∘ v) = v := funext fun i => LinearMap.congr_fun t (v i)
    unfold α
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,r,volume_self]
  intro z
  rw [top_eq u α,_root_.smul_apply,z,smul_zero] at e
  exact zero_ne_one e

def ClosedOn (μ : Measure E) (h : E → W) (d : ℕ) (s : Set E) : Prop :=
  ∀ α : Form W d, weakClosed μ
    (fun z => s.indicator (1 : E → ℝ) z • α.compContinuousLinearMap (fderiv ℝ h z))

theorem conclusion [ProperSpace X] (p : LipschitzWith k h)
    (v : Basis (Fin (d+1)) ℝ E) (u : Basis (Fin (d+1)) ℝ W)
    (j : ∀ᵐ x ∂μ, Function.Injective (fderiv ℝ h x))
    (m : ∀ K, IsCompact K → MeasurableSet (g ⁻¹' K))
    (w : ∀ K, IsCompact K → ClosedOn μ h d (g ⁻¹' K)) :
    ∃ S : Set X, S.Countable ∧ ∀ᵐ x ∂μ, g x ∈ S := by
  let : MeasurableSpace W := borel W
  have : BorelSpace W := ⟨rfl⟩
  let a := minor h (volumeForm u) v
  have b : Bounded a := ⟨meas_minor _ _ _,_,minor_bound p _ _⟩
  have l : Law μ h a := by
    have q : ∀ α : Form W d, weakClosed μ
        (fun z => (1 : E → ℝ) z • α.compContinuousLinearMap (fderiv ℝ h z)) :=
      fun α => by simpa using OrbitForms.constant (μ := μ) p α
    intro x η C R c e r
    simpa only [a,Pi.one_apply,one_mul] using law p OrbitForms.one v u q η c e r
  apply labels p j b (j.mono fun _ e => nonzero v u e) m l
  intro K t
  have e : (g ⁻¹' K).indicator a = fun z => (g ⁻¹' K).indicator (1 : E → ℝ) z * a z := by
    funext z
    by_cases h : z ∈ g ⁻¹' K <;> simp [h]
  rw [e]
  intro x η C R
  exact law p (restrict OrbitForms.one (m K t)) v u (w K t) η

end QINilpotent.PaperII.LocalWeights
