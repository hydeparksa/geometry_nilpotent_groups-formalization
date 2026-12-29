module

public import QINilpotent.PaperII.SymbolTestField.Formula

/-! Smooth coefficient equations as identities of functionals on compactly
supported tests. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
open MeasureTheory Measure NNReal FiniteType
variable [MeasurableSpace G] [BorelSpace G] (vol : Measure G) [IsHaarMeasure vol]
    {θ : G → Form L n} {σ : fullGroup H.horizontal}

noncomputable def coefficientMap (h : smooth e θ) : Chain L n →ₗ[ℝ] C(G, ℝ) where
  toFun C := ⟨fun x => C (θ x),C.continuous.comp h.continuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def observe (h : smooth e θ) :=
  (regular vol e univ).comp (coefficientMap h)

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem observe_apply (h : smooth e θ) (C : Chain L n) (φ : Kernel e) :
    observe vol h C φ = ((∫ y, φ.val y * C (θ y) ∂vol : ℝ) : ℂ) := rfl

omit [FiniteDimensional ℝ V] in
theorem observe_derivative (H : Stratified e D i c) (h : smooth e θ)
    (C : Chain L n) (v : L) :
    observe vol (h.field (stratifiedLaw H) v) C =
      weakField (stratifiedLaw H) univ v (observe vol h C) := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_right e D vol H.smooth
  symm
  apply regular_derivative
  intro x t
  exact C.hasFDerivAt.comp_hasDerivAt t (field_line (stratifiedLaw H) h x v t)

theorem observe_formula (f : Frame H Y μ) (σ : fullGroup H.horizontal)
    (h : smooth e θ) (B : Chain L (n+1)) :
    observe vol (smooth_exterior H h) (pushChain (lift σ) _ B) =
      observe vol h (pushChain (lift σ) _ (boundaryMap H _ B)) +
      ∑ k, weakField (stratifiedLaw H) univ (lift σ (f.basis k))
        (observe vol h (pushChain (lift σ) _ (cap (f.dual k) _ B))) := by
  simp_rw [← observe_derivative vol H h]
  let g := fun k => coefficientMap (h.field (stratifiedLaw H) (lift σ (f.basis k)))
    (pushChain (lift σ) _ (cap (f.dual k) _ B))
  have p : coefficientMap (smooth_exterior H h) (pushChain (lift σ) _ B) =
      coefficientMap h (pushChain (lift σ) _ (boundaryMap H _ B)) + ∑ k, g k := by
    apply ContinuousMap.ext
    intro x
    rw [add_apply,sum_apply]
    exact f.formula (realised σ) h B x
  exact (congrArg (regular vol e univ) p).trans (by rw [map_add,_root_.map_sum]; rfl)

end SymbolTest

end QINilpotent.PaperII
