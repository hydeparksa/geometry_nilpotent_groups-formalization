module

public import QINilpotent.PaperI.ListDilation.Rescale

/-! Restriction to a list and convolution at dyadic scales, including
negative scales. The same action is used on every letter. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported ContDiff

variable {G H Ω : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {S : Action G (Hilbert μ)} {σ : DyadicLaw G}

noncomputable def pull (S : Action G (Hilbert μ)) (π : H →* G) : Action H (Hilbert μ) where
  T := S.T.comp π
  iso g := S.iso (π g)

def pullSpatial (P : Spatial S) (π : H →* G) : Spatial (pull S π) where
  shift g := P.shift (π g)
  mp g := P.mp (π g)
  apply g := P.apply (π g)

theorem pullStrong (hS : S.Strong) {π : H →* G} (h : Continuous π) :
    (pull S π).Strong := fun x => (hS x).comp h

namespace DyadicLaw

variable (σ : DyadicLaw G)

def spatial (P : Spatial S) (i : ℤ) := pullSpatial P (σ.act i)

theorem strong (hS : S.Strong) (i : ℤ) : (pull S (σ.act i)).Strong :=
  pullStrong hS (σ.cont i)

variable [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
    (hS : S.Strong)

noncomputable def kernel (f : C_c(G, ℝ)) (i : ℤ) :=
  convolve ν (σ.strong hS i) f

theorem kernel_apply (f : C_c(G, ℝ)) (i : ℤ) (x : Hilbert μ) :
    σ.kernel ν hS f i x = ∫ g, f g • S.T (σ.act i g) x ∂ν := rfl

include hS in
theorem kernel_int (f : C_c(G, ℝ)) (i : ℤ) (x : Hilbert μ) :
    Integrable (fun g => f g • S.T (σ.act i g) x) ν :=
  weighted_int ν (σ.strong hS i) f x

theorem kernel_norm (f : C_c(G, ℝ)) (i : ℤ) (x : Hilbert μ) :
    ‖σ.kernel ν hS f i x‖ ≤ massAbs ν f * ‖x‖ := convolve_norm _ _ _ _

theorem kernel_moments [IsProbabilityMeasure μ] (P : Spatial S) (f : C_c(G, ℝ)) (i : ℤ)
    (x : Hilbert μ) (mx : HasMoments μ (x : Ω → ℝ)) :
    HasMoments μ (σ.kernel ν hS f i x : Ω → ℝ) :=
  convolve_moments ν _ (σ.spatial P i) f mx

theorem kernel_adjoint [IsTopologicalGroup G] [IsInvInvariant ν]
    (f : C_c(G, ℝ)) (i : ℤ) (x y : Hilbert μ) :
    ⟪σ.kernel ν hS f i x,y⟫ = ⟪x,σ.kernel ν hS (reflect f) i y⟫ :=
  convolve_adjoint _ _ _ _ _

variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] {e : ExpChart G L}

theorem kernel_expand (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    (d i : ℤ) (f : C_c(G, ℝ)) :
    σ.kernel ν hS (σ.expand e d f) i = σ.kernel ν hS f (i+d) := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [kernel_apply,kernel_apply,σ.expand_integral e hν]
  simp only [σ.add]

end DyadicLaw

end QINilpotent.PaperI.Transfer
