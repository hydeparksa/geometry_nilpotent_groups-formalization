module

public import QINilpotent.PaperI.EstimateRaw.Algebra
public import QINilpotent.PaperI.EstimateRaw.Words
public import QINilpotent.PaperI.PolynomialMoments.Product

/-! Differentiating a high random distribution along a random left
invariant vector field with polynomial moments. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

open Scaling
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace L] {ν : Measure L} {W U : Raw L Ω}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} [BorelSpace L] [IsAddHaarMeasure ν]
    (H : Stratified e δ i c)

theorem RawHigh.field (h : RawHigh e μ (Square μ) ν W) (x : L) :
    RawHigh e μ (Square μ) ν (pre (leftS H.central x) W) := by
  obtain ⟨m,h⟩ := h
  refine ⟨c*(m-1),fun K hK => ?_⟩
  obtain ⟨b,B,hB,f⟩ := h.bound hK
  obtain ⟨A,hA,t⟩ := field_size (stratifiedLaw H) hK b x
  refine ⟨b+1,_,hB.scale A,?_⟩
  filter_upwards [f] with ω hω
  intro n φ hs hc ha
  rw [pre_apply,leftS_test]
  exact hω n _ (hs.field (stratifiedLaw H) x)
    (((hc.words H).anyField H x).ordinary H le_rfl) _ hA
    (by simpa only [mul_one] using t hs ha)

noncomputable def randomField (C : CentralFiltration e c) (x : Ω → L) (W : Raw L Ω) :
    Raw L Ω :=
  fun n ω => (W n ω).comp (leftS C (x ω))

omit [MeasurableSpace L] [MeasurableSpace Ω] [BorelSpace L] in
theorem randomField_basis (C : CentralFiltration e c) (x : Ω → L) {ι : Type*}
    [Fintype ι] (b : Basis ι ℝ L) :
    randomField C x W =
      ∑ j, factorRaw (fun ω => b.coord j (x ω)) (pre (leftS C (b j)) W) := by
  funext n ω
  apply ContinuousLinearMap.ext
  intro f
  let T : L →ₗ[ℝ] ℝ := {
    toFun y := W n ω (leftS C y f)
    map_add' y z := by rw [leftS_add,map_add]
    map_smul' t y := by rw [leftS_smul,map_smul,RingHom.id_apply] }
  have eq := congrArg T (b.sum_repr (x ω))
  rw [_root_.map_sum] at eq
  simp only [map_smul] at eq
  simp only [Finset.sum_apply,sum_apply]
  exact eq.symm

theorem RawHigh.random (h : RawHigh e μ (Square μ) ν W) {x : Ω → L}
    (hx : PolyMoments μ x) : RawHigh e μ (Square μ) ν (randomField H.central x W) := by
  let b := Module.finBasis ℝ L
  rw [randomField_basis H.central x b]
  exact RawHigh.sum _ fun j _ => (h.field H (b j)).factor (hx.linear (b.coord j))

end QINilpotent.PaperI.Estimates
