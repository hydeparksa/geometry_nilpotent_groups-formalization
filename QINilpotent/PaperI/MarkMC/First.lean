module

public import QINilpotent.PaperI.MarkMC.Ideal

/-! Projecting the weak equation to the intrinsic first layer. -/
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
variable (hS : Stationary S) (law : smoothLaw e) (h : MC e S ψ) (hn : Attains N ψ)

theorem Within.mean_mem {p : Values H (Hilbert μ)} (hp : Within N p) : mean μ p ∈ N := by
  apply (Submodule.Quotient.mk_eq_zero N.toSubmodule).mp
  change N.toSubmodule.mkQ (mean μ p) = 0
  have he : ∀ x ∈ N, N.toSubmodule.mkQ x = 0 :=
    fun x hx => (Submodule.Quotient.mk_eq_zero N.toSubmodule).mpr hx
  rw [← mean_push,hp.kill he,map_zero]

noncomputable def eta (g : H →ₗ[ℝ] U) (ψ : L →ₗ[ℝ] Values H (Hilbert μ)) :=
  (push g).comp (fluct.comp ψ)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem eta_centred (hS : Stationary S) (g : H →ₗ[ℝ] U) (a : L) :
    Centred S (eta g ψ a) := fun f => fluct_zero hS _ (f.comp g)

include hS law h hn

theorem MC.in_second (a b : L) :
    avg ψ (e.ad a b) - ⁅avg ψ a,avg ψ b⁆ ∈ ⁅N,N⁆ := by
  obtain ⟨r,hr,-⟩ := h.centred hS law a b
  simp only [LinearMap.comp_apply] at hr
  rw [h.curvature hS law,← Realises.bilinear (bracket H) hr]
  exact ((hn a).bracket_mem (hn b) hr).mean_mem

theorem MC.closed [FiniteDimensional ℝ U] (g : H →ₗ[ℝ] U) (R : Coeff e U)
    (hg : ∀ x ∈ ⁅N,N⁆, g x = 0)
    (ha : ∀ a x, x ∈ N → g ⁅avg ψ a,x⁆ = R.r a (g x)) :
    R.rows.Closed S (eta g ψ) := by
  intro a b f u hu
  obtain ⟨r,hr,he⟩ := h.centred hS law a b
  have hk := ((hn a).bracket_mem (hn b) hr).fluct_kill hg
  have hr0 : fluct r (f.comp g) = 0 := LinearMap.congr_fun hk f
  have ht (x y : L) :
      push (bracket H (avg ψ x)) (fluct (ψ y)) (f.comp g) = push (R.r x) (eta g ψ y) f :=
    (hn y).row (f := (f.comp g).comp (bracket H (avg ψ x))) (g := (f.comp (R.r x)).comp g)
      (fun z hz => congrArg f (ha x z hz))
  have hh := he (f.comp g) u hu
  simp only [twistDefect,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply,hr0,
    sub_zero,ht] at hh
  rw [R.on_row,R.on_row,sub_neg_eq_add,← sub_eq_add_neg]
  exact hh

end QINilpotent.PaperI.Mark
