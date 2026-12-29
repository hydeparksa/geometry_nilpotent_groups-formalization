module

public import QINilpotent.PaperII.WeakMinor.Change

/-! Extend the convergence of row determinants to arbitrary
constant forms by finite-dimensional linearity. -/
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

omit [FiniteDimensional ℝ E] in
theorem minor_bounded (b : LipschitzWith k f) (α : Form V d) (w : Fin d → E) :
    Leaf.Bounded (minor f α w) := by
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  exact ⟨meas_minor _ _ _,_,minor_bound b α w⟩

noncomputable def pairing (μ : Measure E) [IsAddHaarMeasure μ]
    (b : LipschitzWith k f) (a : Integrable χ μ) (w : Fin d → E) : Dual ℝ (Form V d) where
  toFun α := ∫ x, minor f α w x * χ x ∂μ
  map_add' α β := by
    simp only [minor,add_apply,add_mul]
    exact integral_add ((minor_bounded b α w).mul_int a) ((minor_bounded b β w).mul_int a)
  map_smul' t α := by
    simp only [minor,smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
    rfl

theorem scalar (b : LipschitzWith k f) (a : Integrable χ μ) (w : Fin d → E)
    (A : V →L[ℝ] Box d) :
    pairing μ b a w ((top d).compContinuousLinearMap A) =
      test μ χ (fun i z => A (f z) i) w := by
  apply integral_congr_ae
  filter_upwards [b.ae_differentiableAt (μ := μ)] with z t
  have c : rows (fun i x => A (f x) i) z = A.comp (fderiv ℝ f z) := by
    ext y i
    let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp A
    exact DFunLike.congr_fun (L.hasFDerivAt.comp z t.hasFDerivAt).fderiv y
  rw [← det_rows,c]
  rfl

theorem convergence (l : ∀ n, LipschitzWith k (F n)) (b : LipschitzWith k f)
    (t : ∀ x, Tendsto (fun n => F n x) U (𝓝 (f x))) (c : ContDiff ℝ ∞ χ)
    (p : HasCompactSupport χ) (w : Fin d → E) (α : Form V d) :
    Tendsto (fun n => ∫ x, minor (F n) α w x * χ x ∂μ) U
      (𝓝 (∫ x, minor f α w x * χ x ∂μ)) := by
  have a : Integrable χ μ := c.continuous.integrable_of_hasCompactSupport p
  let W : Submodule ℝ (Form V d) := {
    carrier := {β | Tendsto (fun n => pairing μ (l n) a w β) U (𝓝 (pairing μ b a w β))}
    zero_mem' := by simp; exact tendsto_const_nhds
    add_mem' := by
      intro β γ h g
      simp only [Set.mem_ofPred, map_add]
      exact Tendsto.add h g
    smul_mem' := by
      intro r β h
      simp only [Set.mem_ofPred,map_smul]
      exact tendsto_const_nhds.smul h }
  suffices z : W = ⊤ from show α ∈ W from z.symm ▸ Submodule.mem_top
  apply FormSpan.minors
  intro A
  change Tendsto _ _ _
  simp_rw [scalar]
  let q (j : Fin d) : V →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp A
  have m : LipRows (fun i => (q i : V → ℝ)) := fun i => ⟨_,(q i).lipschitzWith⟩
  obtain ⟨_,r⟩ := m.common
  exact limit (fun n j => (r j).comp (l n)) (fun j => (r j).comp b)
    (fun j x => ((q j).continuous.tendsto _).comp (t x)) c p w

end QINilpotent.PaperII.WeakMinor
