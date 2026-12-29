module

public import QINilpotent.PaperI.MarkMC.Centred

/-! Fluctuations in an ideal, and changes of linear coordinates valid only on that ideal. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ : L →ₗ[ℝ] Values H (Hilbert μ)}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : LieIdeal ℝ H}

def Within (N : LieIdeal ℝ H) (p : Values H (Hilbert μ)) :=
  ∀ᵐ ω ∂μ, rep p ω ∈ N

def Attains (N : LieIdeal ℝ H) (ψ : L →ₗ[ℝ] Values H (Hilbert μ)) :=
  ∀ a, Within N (fluct (ψ a))

omit [IsProbabilityMeasure μ] in
theorem Within.row {p : Values H (Hilbert μ)} (hp : Within N p)
    {f g : Dual ℝ H} (he : ∀ x ∈ N, f x = g x) : p f = p g := by
  apply Lp.ext
  filter_upwards [hp,rep_real p f,rep_real p g] with ω h a b
  rw [a,b,he _ h]

omit [IsProbabilityMeasure μ] in
theorem Within.push_eq {p : Values H (Hilbert μ)} (hp : Within N p)
    {f g : H →ₗ[ℝ] U} (he : ∀ x ∈ N, f x = g x) : push f p = push g p := by
  apply LinearMap.ext
  intro l
  exact hp.row (f := l.comp f) (g := l.comp g) fun x hx => congrArg l (he x hx)

omit [IsProbabilityMeasure μ] in
theorem Within.kill {p : Values H (Hilbert μ)} (hp : Within N p)
    {f : H →ₗ[ℝ] U} (he : ∀ x ∈ N, f x = 0) : push f p = 0 := by
  rw [hp.push_eq (g := 0) (f := f) he]
  exact LinearMap.ext fun l => by rw [push_apply,LinearMap.comp_zero,map_zero,LinearMap.zero_apply]

theorem Within.fluct_kill [FiniteDimensional ℝ U] {p : Values H (Hilbert μ)} (hp : Within N p)
    {f : H →ₗ[ℝ] U} (he : ∀ x ∈ N, f x = 0) : push f (fluct p) = 0 := by
  rw [push_fluct,← mean_push,hp.kill he,map_zero]
  apply LinearMap.ext
  intro l
  simp only [LinearMap.sub_apply,LinearMap.zero_apply,simple_apply,map_zero,zero_smul,sub_zero]

omit [IsProbabilityMeasure μ] in
theorem Within.bracket_mem {p q r : Values H (Hilbert μ)} (hp : Within N p) (hq : Within N q)
    (hr : Realises r (fun ω => ⁅rep p ω,rep q ω⁆)) : Within ⁅N,N⁆ r := by
  filter_upwards [hp,hq,(rep_real r).unique hr] with ω ha hb he
  rw [he]
  exact LieSubmodule.lie_mem_lie ha hb

end QINilpotent.PaperI.Mark
