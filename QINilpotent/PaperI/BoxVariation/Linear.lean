module

public import QINilpotent.PaperI.BoxVariation.Triangular

/-! For a linear variation, every column is strictly weight-decreasing. Thus an upper triangular variation would vanish. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) {H} (U : Substitution H)
variable (Q : Set G) {κ σ d C K R : ℝ} {m n j : ℕ}
variable {f M U Q}
variable {z : ∀ n : ℕ, Record f M U Q κ σ C n} {l : Ultrafilter ℕ} {u : G → V}
namespace Record.Limits
variable (h : Record.Limits z l u)
include h

variable [IsIsometricSMul G G] [Fintype ι] (hl : (l : Filter ℕ) ≤ atTop)
    (gap : Gap f d) (hs : σ ≤ d) {A : V →ₗ[ℝ] V} (lin : ∀ x, u x = A (H.horizontal.p x))
include hl gap hs lin

theorem strict (j : ι) {s : ℚ} (lev : s ∈ levels f) (ge : f.w j ≤ s) :
    piece f s (A (f.e j)) = 0 := by
  rcases ge.eq_or_lt with rfl|lt
  · have g := h.matching j
    rwa [lin,Horizontal.lift,H.horizontal.proj] at g
  · have g := h.higher hl (hs.trans (gap.le _ (mem_levels f j) s lev lt))
      1 (f.in_layer (i := j) rfl)
    rwa [one_mul,h.one,sub_zero,lin,Horizontal.lift,H.horizontal.proj] at g

theorem not_upper (q : Box f U Q) (hk : κ ≤ 1/5) : ¬ Upper f A := by
  intro up
  have zero : A = 0 := by
    refine f.e.ext fun j => piece_ext f fun s lev => ?_
    rw [LinearMap.zero_apply,map_zero]
    rcases lt_or_ge s (f.w j) with lt|ge
    · exact piece_lower f (up.on_layer (f.in_layer rfl)) lt
    · exact h.strict hl gap hs lin j lev ge
  obtain ⟨w,_,hw⟩ := h.witness hl q (hs.trans (gap.half.trans (by norm_num))) hk
  rw [lin,zero,LinearMap.zero_apply,norm_zero] at hw
  exact one_pos.not_ge hw

end Record.Limits

end QINilpotent.PaperI.Geometry
