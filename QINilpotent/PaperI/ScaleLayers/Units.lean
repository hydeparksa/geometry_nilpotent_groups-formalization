module

public import QINilpotent.PaperI.ScaleLayers.Product

/-! Extension of identities to the graded product. Lines remain one-parameter subgroups. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable [FiniteDimensional ℝ L]

theorem fill {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : ℝ → Y}
    (hf : Continuous f) (hg : Continuous g) (eq : ∀ t, t ≠ 0 → f t = g t) (t : ℝ) :
    f t = g t := by
  by_cases ht : t = 0
  · subst t
    have e' : f =ᶠ[𝓝[≠] (0 : ℝ)] g :=
      eventually_mem_nhdsWithin.mono fun t ht => eq t ht
    exact tendsto_nhds_unique (Tendsto.congr' e' hf.continuousWithinAt) hg.continuousWithinAt
  · exact eq t ht

theorem line (t : ℝ) (x : L) (a b : ℝ) :
    P.prod t (a • x) (b • x) = (a+b) • x := by
  refine fill (P.cont_prod _ _) continuous_const (fun s hs => ?_) t
  rw [P.prod_inv hs,map_smul,map_smul]
  simp only [ExpChart.product,← e.line,e.exp.symm_apply_apply,map_smul,P.cancel hs]

@[simp] theorem prod_left (t : ℝ) (x : L) : P.prod t 0 x = x := by
  simpa only [zero_smul,zero_add,one_smul] using P.line t x 0 1

@[simp] theorem prod_right (t : ℝ) (x : L) : P.prod t x 0 = x := by
  simpa only [zero_smul,add_zero,one_smul] using P.line t x 1 0

@[simp] theorem prod_neg (t : ℝ) (x : L) : P.prod t (-x) x = 0 := by
  simpa using P.line t x (-1) 1

theorem double (t : ℝ) (x : L) : P.prod t x x = x+x := by
  simpa only [one_smul,add_smul] using P.line t x 1 1

end Split

end QINilpotent.PaperI.Scaling
