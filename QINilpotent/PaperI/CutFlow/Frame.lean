module

public import QINilpotent.PaperI.CutFlow.Nilpotent
public import QINilpotent.PaperII.Weak.Regular

/-! The bracket of the moving frame for an arbitrary central filtration. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ}
open PaperII.Weak
variable (C : CentralFiltration e c)

noncomputable def triangular : Triangular e where
  depth := c
  stage := C.stage
  start := C.start
  stop := C.stop
  ad x := (e.Ad (e.exp x)).toLinearMap
  conj x y := (e.exp_Ad (e.exp x) y).symm
  raise := by
    intro p q a y ha hy
    refine ⟨?_,ad_lower C hy _⟩
    have hh := derivative_mem_submodule (N := C.stage (p+1))
      (ExpChart.Ad_deriv C.smooth a y) (fun s => by
        rw [ExpChart.ad_skew C.smooth]
        exact Submodule.neg_mem _ (C.lower _ ha)) 1
    rwa [one_smul,zero_smul,e.zero,e.Ad_one] at hh

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem frame_der {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (law : smoothLaw e)
    {f : G → Y} (hf : smooth e f) (x v : L) :
    fderiv ℝ (f ∘ e.exp) x (e.psi x v) = field e v f (e.exp x) := by
  let a := fun z => e.product (x,z)
  have hc : ContDiff ℝ ∞ (f ∘ e.exp) := hf
  have eq := ((hc.differentiable (by simp) (a 0)).hasFDerivAt.comp 0
    (show HasFDerivAt a (e.psi x) 0 from ExpChart.left_at_zero law x)).fderiv
  have h : (f ∘ e.exp) ∘ a = fun z => f (e.exp x * e.exp z) := by
    funext z
    simp only [a,ExpChart.product,Function.comp_apply,e.exp.apply_symm_apply]
  rw [h,show a 0 = x by simp [a,ExpChart.product,e.zero]] at eq
  exact DFunLike.congr_fun eq.symm v

include C in
theorem frame_bracket (v w x : L) :
    fderiv ℝ (fun y => e.psi y w) x (e.psi x v) -
      fderiv ℝ (fun y => e.psi y v) x (e.psi x w) = e.psi x (e.ad v w) := by
  have hl : smooth e e.exp.symm := by
    unfold smooth
    rw [Homeomorph.symm_comp_self]
    exact contDiff_id
  have hd (a b : L) := frame_der C.smooth (hl.field C.smooth a) x b
  have br : bracket (triangular C) v w = e.ad v w :=
    (ExpChart.ad_deriv_apply C.smooth v w).deriv
  exact ((congrArg₂ (· - ·) (hd w v) (hd v w)).trans
    (field_commutator (triangular C) C.smooth hl _ _ _)).trans (by rw [br]; rfl)

end QINilpotent.PaperI.Cuts
