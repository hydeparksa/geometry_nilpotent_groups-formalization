module

public import QINilpotent.PaperI.ExampleContact.Recipe

/-! Solving the vertical equation and extending the solution across the strip boundaries. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane V area)
open Real Metric
open scoped NNReal
namespace Recipe
variable (D : Recipe) {t : ℝ} {p : Plane}

noncomputable def q (t : ℝ) (p : Plane) :=
  if p.2 ∈ Ioo (0:ℝ) 1 then Implicit.point (D.equation t p) else p.2

theorem interior {y : ℝ} (h : y ∈ middle) : y ∈ Ioo (0:ℝ) 1 :=
  ⟨(by norm_num : (0:ℝ) < 1/8).trans_le h.1,h.2.trans_lt (by norm_num : (7:ℝ)/8 < 1)⟩

theorem edge (ht : |t| < D.δ) (hp : p.2 ∉ middle) : D.q t p = p.2 := by
  unfold q
  split
  next h =>
    refine Implicit.unique (D.contraction ht h) ?_
    simp [equation,D.first.flat p hp]
  rfl

theorem apply (ht : |t| < D.δ) (p : Plane) :
    D.q t p = p.2 + t * D.b p.2 * D.U (p.1,D.q t p) := by
  by_cases hp : p.2 ∈ Ioo (0:ℝ) 1
  · rw [q,ite_eq_left hp]
    exact (Implicit.eq (D.contraction ht hp)).symm
  have he : p.2 ∉ middle := mt interior hp
  rw [D.edge ht he]
  simp [D.first.flat p he]

theorem period (t x y : ℝ) : D.q t (x+2*Real.pi,y) = D.q t (x,y) := by
  have he : D.equation t (x+2*Real.pi,y) = D.equation t (x,y) := by
    funext z
    simp [equation,D.first.period x z]
  simp [q,he]

theorem q_zero (p : Plane) : D.q 0 p = p.2 := by
  simpa using D.apply (show |(0:ℝ)| < D.δ by simpa using D.pos) p

theorem smooth_q (ht : |t| < D.δ) (p : Plane) :
    ContDiffAt ℝ ∞ (Function.uncurry D.q) (t,p) := by
  have h₀ : ∀ᶠ u in 𝓝 (t,p), |u.1| < D.δ :=
    continuous_fst.abs.continuousAt.eventually (gt_mem_nhds ht)
  by_cases hp : p.2 ∈ Ioo (0:ℝ) 1
  · have h₁ : ∀ᶠ u in 𝓝 (t,p), u.2.2 ∈ Ioo (0:ℝ) 1 :=
      continuous_snd.snd.continuousAt.eventually (isOpen_Ioo.mem_nhds hp)
    let g : ℝ × Plane → ℝ → ℝ := Function.uncurry D.equation
    have hg : ContDiff ℝ ∞ (Function.uncurry g) := by
      have := D.first.smooth
      unfold g Function.uncurry equation b
      fun_prop
    have sm : ∀ᶠ u in 𝓝 (t,p), Implicit.Small (g u) :=
      (h₀.and h₁).mono fun _ h => D.contraction h.1 h.2
    refine (Implicit.smooth sm hg.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [h₁] with u hu
    exact ite_eq_left hu
  have h₁ : ∀ᶠ u in 𝓝 (t,p), u.2.2 ∉ middle :=
    continuous_snd.snd.continuousAt.eventually
      (isClosed_Icc.isOpen_compl.mem_nhds (mt interior hp))
  exact contDiffAt_snd.snd.congr_of_eventuallyEq ((h₀.and h₁).mono fun _ h => D.edge h.1 h.2)

end Recipe

end QINilpotent.PaperI.Examples.Contact
