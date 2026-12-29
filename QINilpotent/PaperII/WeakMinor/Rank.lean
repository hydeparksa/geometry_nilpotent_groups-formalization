module

public import QINilpotent.PaperII.WeakMinor.Zero

/-! The first projection of a bilipschitz plane carries
a nonzero top minor. Approximate the inverse coordinates from
the leaf lemma. Their limiting determinant is one. -/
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

omit [MeasurableSpace E] [BorelSpace E] in
theorem identity (b : Basis (Fin d) ℝ E) (x : E) :
    (rowMatrix (fun j => dual b j) b x).det = 1 := by
  have t : rowMatrix (fun j => dual b j) b x = 1 := by
    ext i j
    change fderiv ℝ (dual b i) x (b j) = _
    rw [(dual b _).hasFDerivAt.fderiv]
    simp [dual,Finsupp.single_apply,Matrix.one_apply]
  rw [t,Matrix.det_one]

theorem rank (h : ApproximatesCoordinates μ f) (n : finrank ℝ E = d) : null μ f d ≠ ⊤ := by
  intro z
  let b := finBasisOfFinrankEq ℝ E n
  let ξ (i) := dual b i
  choose K q a l t w using fun i => h (ξ i)
  let A := Finset.univ.sup K
  have m (i) : K i ≤ A := Finset.le_sup (Finset.mem_univ _)
  let P (n : ℕ) (i) := q i n
  let φ := bump E 0
  let χ := φ.normed μ
  have y : Tendsto (fun n => test μ χ (P n) b) atTop
      (𝓝 (test μ χ (fun j => ξ j) b)) :=
    limit (fun n i => (l i n).weaken (m i)) (fun i => (a i).weaken (m i))
      t φ.contDiff_normed φ.hasCompactSupport_normed _
  have o : test μ χ (fun j => ξ j) b = 1 := by
    simp only [test,ξ,identity,one_mul]
    exact φ.integral_normed
  have e (n : ℕ) : test μ χ (P n) b = 0 := by
    choose C _ r using fun i => w i n
    apply integral_eq_zero_of_ae
    filter_upwards [every z,ae_all_iff.mpr r] with x u v
    let L : V →L[ℝ] Box d := ContinuousLinearMap.pi fun i => C i x
    have j : rows (P n) x = L.comp (fderiv ℝ f x) := by
      ext w i
      exact v i w
    rw [← det_rows,j]
    exact mul_eq_zero_of_left (u ((top d).compContinuousLinearMap L) b) _
  simp_rw [e,o] at y
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds y)

end QINilpotent.PaperII.WeakMinor
