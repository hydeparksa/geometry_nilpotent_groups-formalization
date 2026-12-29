module

public import QINilpotent.PaperII.Gradient.Coefficient

/-! The projected gradient inequality for an orthogonal action.
The representation may have invariant vectors. Only derivatives
occur on the two sides. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module MeasureTheory Measure Weak Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff

namespace Projected
open FiniteType OrthogonalAction

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    (A : τ → κ × ι → ℝ)
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    (v : Basis ι ℝ V)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : OrthogonalAction G E) [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsHaarMeasure μ] [IsMulRightInvariant μ]
    {u : κ → E} {du : κ × ι → E}
    [CompleteSpace E]

theorem reduction {m : ℕ} (hm : bound c m (range (row A))) (a : κ) {φ : Kernel e}
    (h : φ ∈ wordRange (stratifiedLaw H) (fun j => i (v j)) univ m) :
    ∃ ψ : τ → Kernel e, ∀ (u : κ → E) (du : κ × ι → E),
      Derivatives (e := e) (i := i) v ρ u du →
      ρ.Reduces μ D φ (u a) ψ (apply A du) := by
  obtain ⟨ψ,hψ⟩ := transfer A H v hm a h
  refine ⟨ψ,fun u du hd j => ext_inner_left ℝ fun z => ?_⟩
  have eq := hψ _ _ (scaled_equations A H v ρ μ hd (zpow_pos (by norm_num : (0 : ℝ) < 2) j) z)
  simp only [coeff_apply,LinearMap.comp_apply,Complex.ofReal_re] at eq
  rw [real_inner_smul_right,inner_sum,Finset.mul_sum]
  refine eq.trans (Finset.sum_congr rfl fun b _ => ?_)
  dsimp only [dyadic]
  rw [map_smul,real_inner_smul_right]
  rfl

omit [IsMulRightInvariant μ] in
include H μ in
theorem component_bound (hA : rankFree A) (p : κ × ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : κ → E) (du : κ × ι → E),
      Derivatives (e := e) (i := i) v ρ u du → ‖du p‖ ≤ C * ‖apply A du‖ := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  have := haar_log e D μ H.smooth
  have := haar_inv e D μ H.smooth
  have := haar_right e D μ H.smooth
  obtain ⟨m,hm⟩ := identities A hA c
  obtain ⟨φ,mass,hφ⟩ := dyadic_difference H (μ.map e.exp.symm) v m
  have mass' : (∫ g, φ.val g ∂μ) = 1 := (integral_chart μ e φ.val).trans mass
  obtain ⟨ψ,hψ⟩ := reduction A H v ρ μ hm p.1 hφ
  obtain ⟨C,pos,bd⟩ := ρ.estimate μ H (v p.2) mass' ψ
  exact ⟨C,pos,fun u du hd => bd (u p.1) (du p) _ (hd p) (hψ _ _ hd)⟩

omit [IsMulRightInvariant μ] in
include H μ in
theorem representation (hA : rankFree A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : κ → E) (du : κ × ι → E),
      Derivatives (e := e) (i := i) v ρ u du → ‖du‖ ≤ C * ‖apply A du‖ := by
  choose K pos bd using component_bound A H v ρ μ hA
  have nn := Finset.sum_nonneg (s := Finset.univ) fun p _ => pos p
  refine ⟨∑ p, K p,nn,fun u du hd => (pi_norm_le_iff_of_nonneg
    (mul_nonneg nn (norm_nonneg _))).mpr fun p => ?_⟩
  exact (bd p u du hd).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := K) (fun q _ => pos q) (Finset.mem_univ p)) (norm_nonneg _))

end Projected
end QINilpotent.PaperII
