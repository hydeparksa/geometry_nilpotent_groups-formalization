module

public import QINilpotent.PaperII.WeakMinor.Forms

/-! The constant forms with almost everywhere vanishing
pullback form a subspace. This vanishing passes to equi-Lipschitz
pointwise limits. -/
@[expose] public section
namespace QINilpotent.PaperII.WeakMinor
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {χ : E → ℝ} {k l : ℝ≥0} {x : E} {d : ℕ} {w : Fin d → E}
    {f : E → V} {F : ℕ → E → V} {U : Filter ℕ} {α β : Form V d}

def null (μ : Measure E) (f : E → V) (d : ℕ) : Submodule ℝ (Form V d) where
  carrier := {α | ∀ᵐ x ∂μ, ∀ w, minor f α w x = 0}
  zero_mem' := by simp only [Set.mem_ofPred]; exact .of_forall fun _ _ => rfl
  add_mem' := by
    intro α β h g
    simp only [Set.mem_ofPred] at h g ⊢
    filter_upwards [h,g] with x a b w
    exact (show minor f α w x + minor f β w x = 0 by rw [a,b,add_zero])
  smul_mem' := by
    intro r α h
    simp only [Set.mem_ofPred] at h ⊢
    filter_upwards [h] with x a w
    exact (show r * minor f α w x = 0 by rw [a,mul_zero])

omit [FiniteDimensional ℝ E] [IsAddHaarMeasure μ] [BorelSpace E] [FiniteDimensional ℝ V] in
theorem mem_null : α ∈ null μ f d ↔ ∀ᵐ x ∂μ, ∀ w, minor f α w x = 0 := Iff.rfl

omit [FiniteDimensional ℝ E] [IsAddHaarMeasure μ] [BorelSpace E] in
theorem every (h : null μ f d = ⊤) :
    ∀ᵐ x ∂μ, ∀ α : Form V d, ∀ w, minor f α w x = 0 := by
  let b := finBasis ℝ (Form V d)
  have a (i) : ∀ᵐ x ∂μ, ∀ w, minor f (b i) w x = 0 := show b i ∈ null μ f d by rw [h]; trivial
  filter_upwards [ae_all_iff.mpr a] with x m α w
  change simple (fderiv ℝ f x ∘ w) α = 0
  rw [← b.sum_repr α,map_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [map_smul,show simple _ _ = _ from m i w,smul_zero]

theorem vanishing [U.NeBot] (l : ∀ n, LipschitzWith k (F n)) (b : LipschitzWith k f)
    (t : ∀ x, Tendsto (fun n => F n x) U (𝓝 (f x))) (h : ∀ n, α ∈ null μ (F n) d) :
    α ∈ null μ f d := by
  have z (w : Fin d → E) : ∀ᵐ x ∂μ, minor f α w x = 0 := by
    obtain ⟨m,C,q⟩ := minor_bounded b α w
    have r : LocallyIntegrable (minor f α w) μ := by
      apply (continuous_const (y := C)).locallyIntegrable.mono m.aestronglyMeasurable
      filter_upwards with x using (q x).trans (Real.le_norm_self _)
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero r
    intro χ c p
    simp_rw [smul_eq_mul,mul_comm (χ _)]
    apply tendsto_nhds_unique (convergence l b t c p w α)
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [mem_null.mp (h n)] with x e using mul_eq_zero_of_left (e w) _
  let b := finBasis ℝ E
  rw [mem_null]
  filter_upwards [ae_all_iff.mpr (fun j => z (b ∘ j))] with x a w
  have c : α.compContinuousLinearMap (fderiv ℝ f x) = 0 :=
    Forms.coordinates_injective b d (funext a)
  exact DFunLike.congr_fun c w

end QINilpotent.PaperII.WeakMinor
