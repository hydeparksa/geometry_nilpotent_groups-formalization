module

public import QINilpotent.PaperI.ThresholdCuts.Cross

/-! Reflection is an orthogonal involution. It reverses the X flow, preserves the Y flow, and respects every summand of the flag. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold.Strips.Law
open Cuts Mark Examples.Heis
open scoped RealInnerProductSpace ENNReal
variable {R : ℕ → ℝ} (L : Law R)

noncomputable def J : Hilbert L.μ →L[ℝ] Hilbert L.μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ L.ι L.preserve).toContinuousLinearMap

theorem J_apply (u : Hilbert L.μ) : ⇑(L.J u) =ᵐ[L.μ] u ∘ L.ι :=
  Lp.coeFn_compMeasurePreserving u L.preserve

theorem J_iso (u v : Hilbert L.μ) : ⟪L.J u,L.J v⟫ = ⟪u,v⟫ :=
  (Lp.compMeasurePreservingₗᵢ ℝ L.ι L.preserve).inner_map_map u v

theorem J_invol (u : Hilbert L.μ) : L.J (L.J u) = u := by
  refine Lp.ext ((L.J_apply _).trans
    ((L.preserve.quasiMeasurePreserving.ae_eq_comp (L.J_apply u)).trans ?_))
  exact ae_of_all _ fun p => congrArg u (L.invol p)

theorem J_symm (u v : Hilbert L.μ) : ⟪L.J u,v⟫ = ⟪u,L.J v⟫ := by
  have hh := L.J_iso u (L.J v)
  rwa [L.J_invol] at hh

theorem J_action (g h : H) (hx : g.x = -h.x) (hy : g.y = h.y) (u : Hilbert L.μ) :
    L.J (L.S.T g u) = L.S.T h (L.J u) := by
  refine Lp.ext ((L.J_apply _).trans
    ((L.preserve.quasiMeasurePreserving.ae_eq_comp (L.acts g u)).trans ?_))
  refine EventuallyEq.trans ?_ (((L.acts h _).trans
    ((L.mp h).quasiMeasurePreserving.ae_eq_comp (L.J_apply u))).symm)
  refine ae_of_all _ fun p => ?_
  simp only [Function.comp_apply,L.reverse,L.plane g ⟨-h.x,h.y,0⟩ hx hy]

theorem J_X (t : ℝ) (u : Hilbert L.μ) :
    L.J (L.S.T (e.exp (t • X)) u) = L.S.T (e.exp ((-t) • X)) (L.J u) :=
  L.J_action _ _ (by rw [expX,expX]; simp) (by rw [expX,expX]) u

theorem J_Y (t : ℝ) (u : Hilbert L.μ) :
    L.J (L.S.T (e.exp (t • Y)) u) = L.S.T (e.exp (t • Y)) (L.J u) :=
  L.J_action _ _ (by simp) rfl u

theorem J_fixed {u : Hilbert L.μ} (hu : Step.Fixed e L.S X u) :
    Step.Fixed e L.S X (L.J u) := by
  intro t
  have h := L.J_X (-t) u
  rw [neg_neg,hu] at h
  exact h.symm

theorem J_full {u : Hilbert L.μ} (hu : u ∈ (Space.fixed L.S ⊤).W) :
    L.J u ∈ (Space.fixed L.S ⊤).W := by
  refine (Space.mem_fixed _ _).mpr fun h _ => ?_
  rw [← L.J_action ⟨-h.x,h.y,0⟩ h rfl rfl,(Space.mem_fixed _ _).mp hu _ (Subgroup.mem_top _)]

theorem J_flag (i : Fin 3) : MapsTo L.J (L.flag.M i).W (L.flag.M i).W := by
  intro u hu
  fin_cases i
  · rw [L.zero_mem hu,map_zero]
    exact Submodule.zero_mem _
  · refine (L.one_mem _).mpr fun x hx => ?_
    rw [← L.J_symm]
    exact (L.one_mem _).mp hu _ (L.J_fixed hx)
  obtain ⟨hx,hy⟩ := (L.two_mem _).mp hu
  refine (L.two_mem _).mpr ⟨L.J_fixed hx,(Submodule.mem_orthogonal _ _).mpr ?_⟩
  intro v hv
  rw [← L.J_symm]
  exact (Submodule.mem_orthogonal _ _).mp hy _ (L.J_full hv)

end Threshold.Strips.Law

end QINilpotent.PaperI
