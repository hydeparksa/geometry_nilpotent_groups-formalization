module

public import QINilpotent.PaperII.Sobolev.Energy

/-! Paper II §2, the projected gradient inequality for weak derivatives.
The input and its weak gradient have square integrable components.
Compact support is unnecessary here. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module MeasureTheory Measure Weak Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff

namespace Sobolev
open OrthogonalAction
open Projected
open scoped InnerProductSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Submodule ℝ (EuclideanSpace ℝ (κ × ι)))
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    (v : Basis ι ℝ V) [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

structure HasGradient (u : κ → G → ℝ) (X : G → EuclideanSpace ℝ (κ × ι)) : Prop where
  input : ∀ a, MemLp (u a) 2 μ
  grad : ∀ p, MemLp (fun g => X g p) 2 μ
  weak : ∀ p : κ × ι, ∀ φ : Kernel e, (∫ g, φ.val g * X g p ∂μ) =
    -(∫ g, field e (i (v p.2)) φ.val g * u p.1 g ∂μ)

include H in
theorem weak_gradient (h : noRankOne B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : κ → G → ℝ) (X : G → EuclideanSpace ℝ (κ × ι)),
      HasGradient (e := e) (i := i) v μ u X →
      normTwo μ X ≤ C * normTwo μ (fun g => Bᗮ.starProjection (X g)) := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_right e D μ H.smooth
  obtain ⟨C,pos,bd⟩ := representation (projection B) H v (right μ) μ
    ((rankFree_projection B).mpr h)
  let d := Real.sqrt (Fintype.card (κ × ι))
  refine ⟨d * C,mul_nonneg (Real.sqrt_nonneg _) pos,fun u X hw => ?_⟩
  let f (a : κ) := (hw.input a).toLp (u a)
  let w (p : κ × ι) := (hw.grad p).toLp (fun g => X g p)
  have he (p : κ × ι) : (w p : G → ℝ) =ᵐ[μ] fun g => X g p := (hw.grad p).coeFn_toLp
  have diff : Derivatives (e := e) (i := i) v (right μ) f w := by
    intro p
    rw [← weak_iff_generator μ (stratifiedLaw H),weak_iff]
    intro φ
    refine Eq.trans ?_ ((hw.weak p φ).trans ?_)
    · exact integral_congr_ae ((he p).mono fun g hg => congrArg (φ.val g * ·) hg)
    · apply congrArg Neg.neg
      exact integral_congr_ae ((hw.input p.1).coeFn_toLp.symm.mono fun g hg =>
        congrArg (field e (i (v p.2)) φ.val g * ·) hg)
  rw [← energy_eq he,← energy_eq (projected_ae B he),mul_assoc]
  exact (energy_le w).trans (mul_le_mul_of_nonneg_left ((bd f w diff).trans
    (mul_le_mul_of_nonneg_left (norm_le_energy _) pos)) (Real.sqrt_nonneg _))

end Sobolev
end QINilpotent.PaperII
