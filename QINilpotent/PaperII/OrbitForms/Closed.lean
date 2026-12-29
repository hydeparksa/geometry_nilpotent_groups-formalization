module

public import QINilpotent.PaperII.Horizon.Tangent

/-! With a fixed weight the forms satisfying the distributional
identity form a linear subspace. Express each equation as a
finite sum of the test functionals for minors. -/
@[expose] public section
namespace QINilpotent.PaperII.OrbitForms
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MeasureTheory.Measure (IsHaarMeasure)
open Graph WeakMinor FormSpan MatrixGroup Variation Adapted Orbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {χ : E → ℝ} {k l : ℝ≥0} {x : E} {d : ℕ} {w : Fin d → E}
    {f : E → V} {F : ℕ → E → V} {U : Filter ℕ} {α β : Form V d}
variable {a : E → ℝ} {v : Fin (d+1) → E} {G : Subgroup (V ≃ₗ[ℝ] V)}
    {R S : Submodule ℝ V} {A : V →L[ℝ] V}

noncomputable def test (μ : Measure E) [IsAddHaarMeasure μ]
    (h : LipschitzWith k f) (b : Leaf.Bounded a) (c : ContDiff ℝ ∞ χ)
    (p : HasCompactSupport χ) (v : Fin (d+1) → E) : Dual ℝ (Form V d) :=
  ∑ i, sign i • WeakMinor.pairing μ h (b.mul_int (test_integrable c p (v i))) (i.removeNth v)

omit [FiniteDimensional ℝ E] in
theorem identity (h : LipschitzWith k f) (b : Leaf.Bounded a) (c : ContDiff ℝ ∞ χ)
    (p : HasCompactSupport χ) (v : Fin (d+1) → E) (α : Form V d) :
    (∫ x, Forms.wedge (fderiv ℝ χ x) (a x • α.compContinuousLinearMap (fderiv ℝ f x)) v ∂μ) =
      test μ h b c p v α := by
  let u i x := a x * minor f α (Fin.removeNth i v) x
  have t (i) : Leaf.Bounded (u i) := by
    obtain ⟨m,C,q⟩ := minor_bounded h α (i.removeNth v)
    obtain ⟨K,r⟩ := b.bound
    refine ⟨b.meas.mul m,K*C,fun x => ?_⟩
    rw [show u i x = a x * _ from rfl,norm_mul]
    exact mul_le_mul (r x) (q x) (norm_nonneg _) ((norm_nonneg _).trans (r x))
  rw [weak_pairing (v := v) t (.of_forall fun _ _ => rfl) c p,test,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  refine congrArg (sign i * ·) (integral_congr_ae ?_)
  filter_upwards with x
  unfold u
  ring

noncomputable def closed (μ : Measure E) [IsAddHaarMeasure μ] (h : LipschitzWith k f)
    (b : Leaf.Bounded a) (d : ℕ) : Submodule ℝ (Form V d) :=
  ⨅ (χ : E → ℝ) (c : ContDiff ℝ ∞ χ) (p : HasCompactSupport χ) (v : Fin (d+1) → E),
    LinearMap.ker (test μ h b c p v)

omit [FiniteDimensional ℝ E] in
theorem mem_closed (h : LipschitzWith k f) (b : Leaf.Bounded a) :
    α ∈ closed μ h b d ↔
      weakClosed μ (fun x => a x • α.compContinuousLinearMap (fderiv ℝ f x)) := by
  simp only [closed,Submodule.mem_iInf,LinearMap.mem_ker,weakClosed]
  constructor <;> intro t χ c p v
  · rw [identity h b c p,t]
  rw [← identity,t χ c p]

omit [FiniteDimensional ℝ E] in
theorem of_zero (h : LipschitzWith k f) (b : Leaf.Bounded a)
    (t : ∀ᵐ x ∂μ, ∀ w, a x * minor f α w x = 0) : α ∈ closed μ h b d := by
  rw [mem_closed]
  intro χ c p v
  apply integral_eq_zero_of_ae
  filter_upwards [t] with x e
  have z : a x • α.compContinuousLinearMap (fderiv ℝ f x) = 0 :=
    ContinuousAlternatingMap.ext e
  simp [z,Forms.wedge_apply]

end QINilpotent.PaperII.OrbitForms
