module

public import QINilpotent.PaperI.MarkRows.MeanZero

/-! The ordinary two-layer projections and the left logarithmic transformation law on representatives. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {H N V Z : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {l : ExpChart N H} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
    {b d θ ψ : Values H (Hilbert μ)}

structure Ordinary (l : ExpChart N H) (V Z : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  smooth : smoothLaw l
  p : H →ₗ[ℝ] V
  q : H →ₗ[ℝ] Z
  γ : V →ₗ[ℝ] V →ₗ[ℝ] Z
  skew : ∀ v w, γ v w = -γ w v
  kill : ∀ v w, p (l.ad v w) = 0
  br : ∀ v w, q (l.ad v w) = γ (p v) (p w)

def Gauged (l : ExpChart N H) (b d θ ψ : Values H (Hilbert μ)) :=
  ∀ᵐ ω ∂μ, rep ψ ω = gauge l (rep b ω) (rep d ω) (rep θ ω)

namespace Ordinary
variable (O : Ordinary l V Z)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z] in
theorem first (h : Gauged l b d θ ψ) :
    push O.p ψ = push O.p θ + push O.p d := by
  apply Realises.eq ((rep_real ψ).push O.p)
  apply (((rep_real θ).push O.p).add ((rep_real d).push O.p)).congr
  filter_upwards [h] with ω hw
  rw [hw,gauge_one O.smooth _ O.kill]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z] in
theorem second (h : Gauged l b d θ ψ) :
    Realises (push O.q ψ) (fun ω =>
      O.q (rep θ ω) + O.q (rep d ω) - O.γ (O.p (rep b ω)) (O.p (rep θ ω)) -
        (1/2 : ℝ) • O.γ (O.p (rep b ω)) (O.p (rep d ω))) := by
  apply ((rep_real ψ).push O.q).congr
  filter_upwards [h] with ω hw
  rw [hw,gauge_projection O.smooth _ _ _ O.kill O.br]

end Ordinary

end QINilpotent.PaperI.Mark
