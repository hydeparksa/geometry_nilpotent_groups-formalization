module

public import QINilpotent.PaperII.OrbitForms.Closed

/-! All constant forms pull back to weakly closed forms.
If a projected derivative vanishes in the required degree off
the selected set, its pullback also satisfies the weighted law. -/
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

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem one : Leaf.Bounded (1 : E → ℝ) := ⟨measurable_const,1,fun _ => by simp⟩

theorem constant (h : LipschitzWith k f) (α : Form V d) :
    weakClosed μ (fun x => α.compContinuousLinearMap (fderiv ℝ f x)) := by
  suffices z : closed μ h one d = ⊤ by
    have m := (mem_closed (μ := μ) h one).mp (show α ∈ _ by rw [z]; trivial)
    simpa only [Pi.one_apply,one_smul] using m
  apply FormSpan.minors
  intro A
  rw [mem_closed]
  have r : ∀ᵐ x ∂μ, finrank ℝ (Leaf.plane (A ∘ f) x) ≤ d := by
    filter_upwards with x
    simpa [Box] using Submodule.finrank_le (Leaf.plane (A ∘ f) x)
  have w : Weight d (fun _ : Submodule ℝ (Box d) => 1) :=
    ⟨⟨1,by simp⟩,measurable_const⟩
  intro χ c p v
  refine Eq.trans (integral_congr_ae ?_) (mult_leaf_one (A.lipschitzWith.comp h) r w (top d) χ c p v)
  filter_upwards [h.ae_differentiableAt] with x t
  unfold weighted Leaf.pull
  rw [fderiv_comp _ A.differentiableAt t,ContinuousLinearMap.fderiv]
  rfl

theorem weighted (h : LipschitzWith k f) (b : Leaf.Bounded a)
    (t : ∀ᵐ x ∂μ, a x = 1 ∨ ∀ w, minor f α w x = 0) : α ∈ closed μ h b d := by
  rw [mem_closed]
  intro χ c p v
  refine Eq.trans (integral_congr_ae ?_) (constant h α χ c p v)
  filter_upwards [t] with x e
  rcases e with g|g
  · rw [g,one_smul]
  have z : α.compContinuousLinearMap (fderiv ℝ f x) = 0 := ContinuousAlternatingMap.ext g
  rw [z,smul_zero]

def Carries (G : Subgroup (V ≃ₗ[ℝ] V)) (R : Submodule ℝ V) (L : E →L[ℝ] V) : Prop :=
  ∃ A ∈ principal G, ∀ v, L v ∈ push A R

omit [FiniteDimensional ℝ E] in
theorem complete (h : LipschitzWith k f) (b : Leaf.Bounded a) (p : PolarGroup G)
    (t : ∀ᵐ x ∂μ, a x ≠ 0 → Carries G R (fderiv ℝ f x))
    (m : FormSpan.Tests G R (closed μ h b d)) :
    ∀ α : Form V d, weakClosed μ (fun x => a x • α.compContinuousLinearMap (fderiv ℝ f x)) := by
  have z := m.complete p (by
    intro α q
    apply of_zero
    filter_upwards [t] with x e w
    by_cases v : a x = 0
    · simp [v]
    obtain ⟨A,u,c⟩ := e v
    exact mul_eq_zero_of_right _ (q A u _ fun i => c (w i)))
  intro α
  apply (mem_closed h b).mp
  rw [z]
  trivial

end QINilpotent.PaperII.OrbitForms
