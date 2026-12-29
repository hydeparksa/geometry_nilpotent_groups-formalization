module

public import QINilpotent.PaperI.MarkMC.Mean

/-! The weak Maurer–Cartan equation and its constant test. -/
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

noncomputable def bracket (H : Type*) [LieRing H] [LieAlgebra ℝ H] : H →ₗ[ℝ] H →ₗ[ℝ] H :=
  LinearMap.mk₂ ℝ (fun x y => ⁅x,y⁆) (fun _ _ _ => add_lie _ _ _)
    (fun _ _ _ => smul_lie _ _ _) (fun _ _ _ => lie_add _ _ _)
    (fun _ _ _ => lie_smul _ _ _)

omit [FiniteDimensional ℝ H] in
theorem bracket_apply (x y : H) : bracket H x y = ⁅x,y⁆ := rfl

omit [FiniteDimensional ℝ H] in
theorem bracket_skew (x y : H) : bracket H x y = -bracket H y x := (lie_skew x y).symm

def MC (e : ExpChart G L) (S : Action G (Hilbert μ)) (ψ : L →ₗ[ℝ] Values H (Hilbert μ)) : Prop :=
  ∀ a b, ∃ r : Values H (Hilbert μ),
    Realises r (fun ω => ⁅rep (ψ a) ω,rep (ψ b) ω⁆) ∧
    ∀ f u, S.Smooth e u →
      ⟪ψ a f,S.D e b u⟫ - ⟪ψ b f,S.D e a u⟫ = ⟪ψ (e.ad a b) f - r f,u⟫

noncomputable def avg (ψ : L →ₗ[ℝ] Values H (Hilbert μ)) := (mean μ).comp ψ

omit [IsTopologicalGroup G] in
theorem smooth_one (hS : Stationary S) (e : ExpChart G L) :
    S.Smooth e (ones μ) := by
  unfold Cuts.Action.Smooth smooth
  simp only [Function.comp_def,hS.fixed]
  exact contDiff_const

omit [IsTopologicalGroup G] in
theorem D_one (hS : Stationary S) (law : smoothLaw e) (a : L) :
    S.D e a (ones μ) = 0 := by
  have hh : S.HasD e a (ones μ) 0 := by
    unfold Cuts.Action.HasD
    simp_rw [hS.fixed]
    exact hasDerivAt_const _ _
  exact HasDerivAt.unique ((smooth_one hS e).hasD law a) hh

namespace MC
variable (hS : Stationary S) (law : smoothLaw e) (h : MC e S ψ)
include hS law h

theorem mean_eq (a b : L) : avg ψ (e.ad a b) = pair (bracket H) (ψ a) (ψ b) := by
  obtain ⟨r,hr,he⟩ := h a b
  rw [← Realises.bilinear (bracket H) hr]
  apply (evalEquiv ℝ H).injective
  apply LinearMap.ext
  intro f
  change f (mean μ (ψ _)) = f (mean μ r)
  have hh := he f _ (smooth_one hS e)
  rw [D_one hS law,D_one hS law,inner_zero_right,inner_zero_right,sub_zero,
    real_inner_comm (ones μ),inner_sub_right,← mean_apply,← mean_apply] at hh
  exact sub_eq_zero.mp hh.symm

theorem curvature (a b : L) : avg ψ (e.ad a b) - ⁅avg ψ a,avg ψ b⁆ =
    pair (bracket H) (fluct (ψ a)) (fluct (ψ b)) := by
  rw [mean_eq hS law h,split_pair _ bracket_skew,bracket_apply]
  exact add_sub_cancel_left _ _

end MC

end QINilpotent.PaperI.Mark
