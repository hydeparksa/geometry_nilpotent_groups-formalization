module

public import QINilpotent.PaperI.EstimateEnergy.TimeRegular

/-!
# An L² approximation estimate on the whole group

The compact kernel has mass one but may change sign. The function may
be any smooth compactly supported real function. Only first derivatives
off the time axis and the combined heat row enter the estimate.
-/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Cuts Sobolev Module

universe u

variable {G L : Type u} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsHaarMeasure μ] {ι : Type*} [Fintype ι]

theorem heat_row_norm (law : smoothLaw e) (I : Finset ι) (X : ι → L) (Y : L)
    (f : Kernel e) :
    realL2 μ (heatRow e Y I X f.val) =
      ‖test μ (testField law univ Y f) +
        ∑ j ∈ I, test μ (testField law univ (X j) (testField law univ (X j) f))‖ := by
  let ψ := fun j => testField law univ (X j) (testField law univ (X j) f)
  apply realL2_ae
  apply (Lp.coeFn_add _ _).trans
  refine (test_ae μ (testField law univ Y f)).add ?_
  filter_upwards [Lp.coeFn_fun_finsetSum I (fun j => test μ (ψ j)),
    ae_all_iff.mpr (fun j => test_ae μ (ψ j))] with z hz eq
  exact hz.trans (Finset.sum_congr rfl fun j _ => eq j)

variable [FiniteDimensional ℝ L] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {d : ℕ}
    (H : Stratified e δ i d) (b : Basis ι ℝ V) (A : GradedScale e)

include H in
theorem regular_gain (I : Finset ι) (Y : L) {a : ℕ} (ha : 0 < a)
    (hx : ∀ r > 0, ∀ j ∈ I, A.act r (i (b j)) = r^a • i (b j))
    (hy : ∀ r > 0, A.act r Y = r^(a*2) • Y)
    (φ : Kernel e) (mass : (∫ g, φ.val g ∂μ) = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : Kernel e) {M t : ℝ},
      (∀ j, i (b j) = Y ∨ ∃ k : ℕ, 0 < k ∧
        (∀ r > 0, A.act r (i (b j)) = r^k • i (b j)) ∧
        realL2 μ (field e (i (b j)) f.val) ≤ M) →
      realL2 μ f.val ≤ M →
      realL2 μ (heatRow e Y I (fun j => i (b j)) f.val) +
        ∑ j ∈ I, realL2 μ (field e (i (b j)) f.val) ≤ M →
      t ∈ Ioc (0:ℝ) 1 →
      realL2 μ (fun z => f.val z - scalarAverage μ A t φ f.val z) ≤ B*M*√t := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_right e δ μ H.smooth
  have := haar_inv e δ μ H.smooth
  obtain ⟨B,hB,gain⟩ := average_gain (regular_strong μ) A μ H b I Y ha hx hy φ mass
  refine ⟨B,hB,?_⟩
  intro f M t axes hf he ht
  let X := fun j => i (b j)
  let D := fun j => testField H.smooth univ (X j)
  have dn (j : ι) : realL2 μ (field e (i (b j)) f.val) = ‖test μ (D j f)‖ :=
    realL2_ae μ (test_ae μ (D j f))
  rw [norm_average_error]
  refine gain (regular_generator μ H.smooth f Y)
    (fun j _ => regular_generator μ H.smooth (D j f) (X j)) ?_ ?_ ?_ ht
  · intro j
    rcases axes j with hj | ⟨k,hk,hj,hd⟩
    · exact .inl hj
    exact .inr ⟨k,_,hk,hj,regular_generator μ H.smooth f (X j),(dn j).symm.le.trans hd⟩
  · exact (realL2_ae μ (test_ae μ f)).symm.le.trans hf
  · simp_rw [heat_row_norm μ H.smooth,dn] at he
    exact he

end QINilpotent.PaperI.Estimates.Heat.Energy
