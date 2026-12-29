module

public import QINilpotent.PaperI.InnerScaling.Projection

/-! The restricted first marking and its scalar fluctuations. -/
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
    (mJ : e.matches J U) (mK : d.matches K N)
    (h : ∀ g : J, ∀ᵐ ω ∂μ, F.b g.val ω ∈ N)

variable {c : ℕ}
    (D : CentralFiltration d m)
    (Q : Split (restrict D mK))

theorem narrow_first (a : U) :
    marking Q (narrowField N U θ) a = innerFirst D mK Q (mean μ (θ a.val)) := by
  rw [marking,LinearMap.comp_apply,LinearMap.comp_apply,narrow_mean]
  rfl

theorem narrow_error (a : U) (l : Dual ℝ N) :
    errorForm Q (narrowField N U θ) l a =
      fluct (θ a.val) (l.comp (innerFirst D mK Q)) := by
  rw [errorForm_apply,narrow_first,fluct_apply,LinearMap.sub_apply,simple_apply]
  rfl

theorem narrow_onto
    (hs : ∀ y ∈ N, ∃ a : U, y - mean μ (θ a.val) ∈ derived d N) (y : N) :
    ∃ a, marking Q (narrowField N U θ) a = Q.pr 0 y := by
  obtain ⟨a,ha⟩ := hs y y.property
  have he := innerFirst_kill D mK Q _ ha
  rw [map_sub,innerFirst_surj,sub_eq_zero] at he
  exact ⟨a,by rw [narrow_first]; exact he.symm⟩

omit [TopologicalSpace G] in
theorem narrow_centred [J.Normal]
    (hc : ∀ a : U, ∀ l : Dual ℝ M, (∀ x ∈ derived d N, l x = 0) →
      fluct (θ a.val) l ∈ (Space.fixed S J).Wᗮ) (l : Dual ℝ N) (a : U) :
    errorForm Q (narrowField N U θ) l a ∈ (Space.fixed (subgroup S J) ⊤).Wᗮ := by
  rw [fixed_subgroup,narrow_error]
  exact hc a _ fun x hx => by rw [LinearMap.comp_apply,innerFirst_kill _ _ _ _ hx,map_zero]

end Cocycle

end QINilpotent.PaperI.Scaling
