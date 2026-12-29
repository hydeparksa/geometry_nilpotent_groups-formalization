module

public import QINilpotent.PaperI.VelocityRestriction.Retract

/-! The restricted cocycle on the matched exponential subgroups. -/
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
variable [IsTopologicalGroup H] {m : ℕ}
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d} (v : F.Velocity e θ)
variable {N : Submodule ℝ M} {U : Submodule ℝ L} {J : Subgroup G} {K : Subgroup H}
    (mJ : e.matches J U) (mK : d.matches K N) (law : smoothLaw d)
    (h : ∀ g : J, ∀ᵐ ω ∂μ, F.b g.val ω ∈ N)

include h
omit [IsTopologicalGroup H] [TopologicalSpace G] [IsProbabilityMeasure μ]

theorem narrow_rule (g k : J) :
    (fun ω => back N (F.b (g*k).val ω)) =ᵐ[μ]
      fun ω => (mK.restrict law).product (back N (F.b g.val ω),
        back N (F.b k.val (F.shift g.val ω))) := by
  filter_upwards [F.rule g.val k.val,h g,(F.mp g.val).quasiMeasurePreserving.ae (h k)]
    with ω e u w
  rw [Subgroup.coe_mul,e,back_product mK law u w]

noncomputable def narrow : Cocycle μ J (mK.restrict law) where
  b g ω := back N (F.b g.val ω)
  shift g := F.shift g.val
  mp g := F.mp g.val
  moments g := (F.moments g.val).linear _
  rule := narrow_rule mK law h

theorem narrow_acts (r : F.Acts S) : (narrow mK law h).Acts (subgroup S J) :=
  fun g => r g.val

theorem narrow_ae (g : J) :
    (fun ω => ((narrow mK law h).b g ω).val) =ᵐ[μ] F.b g.val :=
  (h g).mono fun _ hm => back_val hm

end Cocycle

end QINilpotent.PaperI.Scaling
