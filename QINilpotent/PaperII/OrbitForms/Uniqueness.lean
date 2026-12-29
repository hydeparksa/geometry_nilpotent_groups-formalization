module

public import QINilpotent.PaperII.OrbitForms.Selection

/-! A nonzero top minor determines an orbit label, also after passing
to the common limit. An injective linear map supplies such a minor. -/
@[expose] public section
namespace QINilpotent.PaperII.OrbitForms
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MeasureTheory.Measure (IsHaarMeasure)
open Graph WeakMinor FormSpan MatrixGroup Variation Adapted Orbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {χ : E → ℝ} {k l : ℝ≥0} {x : E} {d : ℕ} {w : Fin d → E}
    {f : E → V} {F : ℕ → E → V} {U : Filter ℕ} {α β : Form V d}
variable {a : E → ℝ} {v : Fin (d+1) → E} {G : Subgroup (V ≃ₗ[ℝ] V)}
    {R S : Submodule ℝ V} {A : V →L[ℝ] V}
variable {L : E →L[ℝ] V}
variable {n : ℕ} {ι : Type*} {P : ι → Submodule ℝ V} {i j : ι}

def Supported (G : Subgroup (V ≃ₗ[ℝ] V)) (R : Submodule ℝ V)
    (W : Submodule ℝ (Form V d)) : Prop :=
  ∀ α, Misses G R α → α ∈ W

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem supported (t : ∀ᵐ x ∂μ, Carries G R (fderiv ℝ f x)) :
    Supported G R (WeakMinor.null μ f d) := by
  intro α h
  apply mem_null.mpr
  filter_upwards [t] with x u w
  obtain ⟨A,m,s⟩ := u
  exact h A m _ (fun j => s (w j))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem supported_unique (p : PolarGroup G) (s : Separated n G P)
    {W : Submodule ℝ (Form V n)} (r : W ≠ ⊤)
    (m : WeakMinor.null μ f n ≤ W)
    (h : Supported G (P i) W) (t : ∀ᵐ x ∂μ, Carries G (P j) (fderiv ℝ f x)) : i = j := by
  by_contra e
  apply r
  refine Tests.complete (R := P i) ?_ p h
  intro A a β
  apply m
  apply mem_null.mpr
  filter_upwards [t] with x u
  exact (s i j e).zero u a (by omega) β

omit [BorelSpace E] in
theorem linear_rank (μ : Measure E) [IsAddHaarMeasure μ] (h : Function.Injective L) :
    WeakMinor.null μ L (finrank ℝ E) ≠ ⊤ := by
  intro m
  obtain ⟨A,t⟩ := L.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  let b := finBasis ℝ E
  obtain ⟨x,q⟩ := (every m).exists
  have v := q ((volumeForm b).compContinuousLinearMap A.toContinuousLinearMap) b
  have z : A.toContinuousLinearMap ∘ (L ∘ b) = b := by
    funext j
    exact DFunLike.congr_fun t (b j)
  rw [minor,L.fderiv,ContinuousAlternatingMap.compContinuousLinearMap_apply,z,volume_self] at v
  exact one_ne_zero v

end QINilpotent.PaperII.OrbitForms
