module

public import QINilpotent.PaperI.MotionOver.Dual

/-! Every scalar row on the intrinsic second layer gives the required class-two coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
namespace Cocycle
variable {F : Cocycle μ G d}
variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (h : F.Marked e S θ) (mom : ∀ a, PolyMoments μ (rep (θ a)))

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] [FiniteDimensional ℝ M] in
theorem layer_pair :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (T : Piece (second I) (third I) W)
      (l : Dual ℝ W), LayerPair d I.toSubmodule V.p (l.comp T.p) ((beta V T).compr₂ l) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V T l
  refine ⟨fun _ _ hz => I.lie_mem hz,?_,?_,?_⟩
  · rw [derived_eq D I]
    exact fun z hz => V.kill z hz
  · intro x hx y hy
    exact congrArg l (beta_proj V T hx hy).symm
  · intro x y
    change l (beta V T x y) = -l (beta V T y x)
    rw [beta_skew V T x y,map_neg]

end Cocycle

end QINilpotent.PaperI.Scaling
