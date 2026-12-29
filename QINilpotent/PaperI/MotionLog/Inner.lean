module

public import QINilpotent.PaperI.MotionLog.Velocity
public import QINilpotent.PaperI.InnerLog.Centred

/-! The displacement on the inner subgroup has exactly the rows used to define residuals. -/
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
namespace Cocycle
variable {F : Cocycle μ G d} {N : Submodule ℝ M} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {p : M →ₗ[ℝ] U} {q : Dual ℝ M} {B : U →ₗ[ℝ] Dual ℝ U}
variable (h : F.Marked e S θ) (mom : ∀ a, PolyMoments μ (rep (θ a)))
    (Q : LayerPair d N p q B) (hn : Concentrated N θ) {J : Subgroup G}
    (inner : ∀ g ∈ J, mean μ (θ (e.exp.symm g)) ∈ N)
    (mark : ∀ ⦃g⦄, g ∈ J → ∀ ⦃k⦄, k ∈ J →
      p (mean μ (θ (e.exp.symm (g*k)))) =
        p (mean μ (θ (e.exp.symm g))) + p (mean μ (θ (e.exp.symm k))))

include D h Q hn inner in
theorem Marked.inN : ∀ g ∈ J, ∀ᵐ ω ∂μ, F.b g ω ∈ N := by
  intro g hg
  have ha : ∀ᵐ ω ∂μ, rep (θ (e.exp.symm g)) ω ∈ N := by
    filter_upwards [hn (e.exp.symm g)] with ω hw
    simpa only [sub_add_cancel] using N.add_mem hw (inner g hg)
  have he := h.velocity.log_mem D Q.ideal ha
  rwa [e.exp.apply_symm_apply] at he

noncomputable def Marked.innerMotion : Motion h.acts.spatial J B :=
  motion D h.acts Q (h.inN D Q hn inner) (fun g => p (mean μ (θ (e.exp.symm g)))) mark

theorem Marked.motion_row (l : Dual ℝ U) (g : G) (hg : g ∈ J) :
    (h.innerMotion D Q hn inner mark).row l g =
      Scalar.integral e S ((fluct.comp θ).flip (l.comp p)) g := by
  have hk : ∀ z ∈ derived d N, l.comp p z = 0 := by
    intro z hz
    rw [LinearMap.comp_apply,Q.kill _ hz,map_zero]
  have he := h.velocity.inner_ae D h.acts h.strong Q.ideal (l.comp p) hk hn g (inner g hg)
  apply Lp.ext
  refine ((h.innerMotion D Q hn inner mark).row_ae l g).trans ?_
  simp only [LinearMap.comp_apply,map_sub p] at he
  exact he.symm

end Cocycle

end QINilpotent.PaperI.Scaling
