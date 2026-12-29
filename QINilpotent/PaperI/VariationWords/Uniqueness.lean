module

public import QINilpotent.PaperI.VariationWords.Equations

/-! A horizontal infinitesimal motion determines both higher variations. We shall compare it with a linear motion on the free group. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {U : Substitution H} {l : Ultrafilter ℕ} {B : V →ₗ[ℝ] V} {u : G → V}

theorem line_unique {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : List V → E} (h : f [] = g [])
    (hf : ∀ w v, f ((0:ℝ) • v :: w) = f w) (hg : ∀ w v, g ((0:ℝ) • v :: w) = g w)
    (d : ∀ w v s, ∃ a : E,
      HasDerivAt (fun t : ℝ => f ((t • v) :: w)) a s ∧
      HasDerivAt (fun t : ℝ => g ((t • v) :: w)) a s) : f = g := by
  funext w
  induction w with
  | nil => exact h
  | cons v w ih =>
    let F (t : ℝ) := f ((t • v) :: w) - g ((t • v) :: w)
    have z (s : ℝ) : HasDerivAt F 0 s := by
      obtain ⟨a,u,p⟩ := d w v s
      simpa only [sub_self] using! u.sub p
    have eq := is_const_of_deriv_eq_zero (fun s => (z s).differentiableAt) (fun s => (z s).deriv)
      1 0
    simpa only [F,hf,hg,ih,one_smul,sub_self,sub_eq_zero] using eq

namespace Motion
variable [IsIsometricSMul G G] {m m' : Motion U l B u}
    {Y Y' : List V → V →L[ℝ] L} {Z Z' : List V → L}

theorem Reads.unique (h : m.Reads Y Z) (h' : m'.Reads Y' Z') : Y = Y' ∧ Z = Z' := by
  have he : Y = Y' := line_unique
    ((tendsto_nhds_unique (h []).1 m.empty.1).trans
      (tendsto_nhds_unique m'.empty.1 (h' []).1))
    (fun w v => (h.zero w v).1) (fun w v => (h'.zero w v).1)
    (fun w v s => ⟨_,(h.deriv w v s).1,(h'.deriv w v s).1⟩)
  subst Y'
  exact ⟨rfl,line_unique
    ((tendsto_nhds_unique (h []).2 m.empty.2).trans
      (tendsto_nhds_unique m'.empty.2 (h' []).2))
    (fun w v => (h.zero w v).2) (fun w v => (h'.zero w v).2)
    (fun w v s => ⟨_,(h.deriv w v s).2,(h'.deriv w v s).2⟩)⟩

end Motion

end QINilpotent.PaperI.Geometry.Variation
