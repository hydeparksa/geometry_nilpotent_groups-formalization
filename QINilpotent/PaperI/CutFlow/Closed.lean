module

public import QINilpotent.PaperI.CutFlow.Pullback

/-! Poincaré's lemma for the left frame, including an explicit primitive along every left segment. -/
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
variable {F : G → L →L[ℝ] ℝ}

def FrameClosed (e : ExpChart G L) (F : G → L →L[ℝ] ℝ) : Prop :=
  ∀ g a b, field e a (fun z => F z b) g - field e b (fun z => F z a) g = F g (e.ad a b)

include C in
theorem frame_symm (h : smooth e F) (hf : FrameClosed e F) (x u v : L) :
    fderiv ℝ (chartForm e F) x u v = fderiv ℝ (chartForm e F) x v u := by
  suffices hh : ∀ a b, fderiv ℝ (chartForm e F) x (e.psi x a) (e.psi x b) =
      fderiv ℝ (chartForm e F) x (e.psi x b) (e.psi x a) by
    simpa only [ExpChart.psi_dexp C.smooth] using hh (e.dexp x u) (e.dexp x v)
  intro a b
  have he := hf (e.exp x) a b
  rw [field_product C.smooth h,field_product C.smooth h,
    ← chart_left C.smooth F x (e.ad a b),← frame_bracket C a b x, map_sub] at he
  linarith

include C in
theorem exists_potential (h : smooth e F) (hf : FrameClosed e F) :
    ∃ f : G → ℝ, ∀ g a (t : ℝ),
      HasDerivAt (fun s : ℝ => f (g * e.exp (s • a))) (F (g * e.exp (t • a)) a) t := by
  obtain ⟨f,hf'⟩ := (convex_univ (𝕜 := ℝ) (E := L)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ ((smooth_form C.smooth h).differentiable (by simp)).differentiableOn
    (fun x _ => frame_symm C h hf x)
  refine ⟨f ∘ e.exp.symm,fun g a t => ?_⟩
  obtain ⟨x,rfl⟩ := e.exp.surjective g
  let z := fun s : ℝ => e.product (x,s • a)
  have cd : ContDiff ℝ ∞ z :=
    C.smooth.comp (contDiff_const.prodMk (contDiff_id.smul contDiff_const))
  have hd := (hf' (z t) (mem_univ _)).comp_hasDerivAt t
    (cd.differentiable (by simp) t).hasDerivAt
  have he : chartForm e F (z t) (deriv z t) = F (e.exp x * e.exp (t • a)) a := by
    rw [chartForm, ContinuousLinearMap.comp_apply, ExpChart.dexp_product C.smooth x a t]
    simp only [z,ExpChart.product,e.exp.apply_symm_apply]
  rw [he] at hd
  exact hd

end QINilpotent.PaperI.Cuts
