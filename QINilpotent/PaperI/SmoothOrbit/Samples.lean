module

public import QINilpotent.PaperI.SmoothOrbit.Directional

/-! Parameter differentiation of one sample, followed by integration by parts on the whole frame. -/
@[expose] public section
namespace QINilpotent.PaperI.Window
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)} {R : FourthAction S}
    {a : L} {u v : Fourth μ}
variable {α : L →ₗ[ℝ] Fourth μ}
variable [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
    (hS : S.Strong) (h : Scalar.Closed S e (lower α))
variable {n : ℕ} {F : Frame e n} (K : F.Kernel)

noncomputable def samples (R : FourthAction S) (α : L →ₗ[ℝ] Fourth μ)
    (F : Frame e n) (r : ℝ) (z : Params n) := increment R e α (F.sample z r)

theorem samples_cont (r : ℝ) : Continuous (samples R α F r) :=
  increment_cont.comp (F.prod_cont _ r)

theorem tested_cont (r : ℝ) (y : Hilbert μ) :
    Continuous (fun z => ⟪embed (samples R α F r z),y⟫) :=
  (embed.continuous.comp (samples_cont _)).inner continuous_const

include C hS h

theorem tested_line (R : FourthAction S) (r : ℝ) {y : Hilbert μ} (hy : S.Smooth e y)
    (i : Fin n) (z : Params n) :
    HasLineDerivAt ℝ (fun w => ⟪embed (samples R α F r w),y⟫)
      (velocity S e α y (samples R α F r z) (F.column i z r)) z (unit i) := by
  unfold HasLineDerivAt
  simp only [samples,F.shift]
  exact directional C hS h R _ _ hy

theorem tested_integral (R : FourthAction S) (r : ℝ) {y : Hilbert μ} (hy : S.Smooth e y)
    (x : L) : (∫ z, K.φ z * velocity S e α y (samples R α F r z) (r • x)) =
      -∫ z, K.div x z * ⟪embed (samples R α F r z),y⟫ :=
  K.transfer C x r (tested_cont _ _) _ (fun i =>
    velocity_cont y (F.column_cont i r) (samples_cont r)) (tested_line C hS h R r hy)

end QINilpotent.PaperI.Window
