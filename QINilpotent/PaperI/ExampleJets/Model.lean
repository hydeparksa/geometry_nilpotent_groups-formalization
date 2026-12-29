module

public import QINilpotent.PaperI.ExampleJets.Bounds

/-! Uniform control by a compact family of local formulae in left translates. Taking one derivative preserves this description. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open scoped ContDiff
open Paths
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

def Fits (K : Set A) (v : A → H → E) (f : H → E) :=
  ∀ g, ∃ s ∈ K, (fun h => f (g*h)) =ᶠ[𝓝 1] v s

def Models (K : Set A) (v : A → H → E) :=
  ∀ s ∈ K, ∀ h : V, ContDiffAt ℝ ∞ (fun w : A × V => v w.1 (H.coord.symm w.2)) (s,h)

variable {K : Set A} {v : A → H → E} {f : H → E}

theorem Models.field (m : Models K v) {s} (hs : s ∈ K) : Field (v s) := by
  refine contDiff_iff_contDiffAt.mpr fun h => ?_
  exact (m s hs h).comp h (contDiffAt_const.prodMk contDiffAt_id)

theorem Models.diff (m : Models K v) : Models K (fun s => D (v s)) := by
  intro s hs h
  let g : (A × V) → V → E := fun w y => v w.1 (H.coord.symm y)
  have hc : ContDiffAt ℝ ∞ (Function.uncurry g) ((s,h),h) :=
    (m s hs h).comp ((s,h),h) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have ht : ContDiffAt ℝ ∞ (fun w : A × V => transport w.2.1.2) (s,h) :=
    smooth_transport.contDiffAt.comp _ contDiffAt_snd.fst.snd
  exact (hc.fderiv (g := Prod.snd) contDiffAt_snd (by simp)).clm_comp ht

theorem Field.comp {u : H → H} (hf : Field f) (hu : Smooth u) : Field (f ∘ u) :=
  by
    have h := ContDiff.comp hf hu
    exact h

theorem Fits.field (m : Models K v) (u : Fits K v f) : Field f := by
  refine contDiff_iff_contDiffAt.mpr fun h => ?_
  let g := H.coord.symm h
  obtain ⟨s,hs,eq⟩ := u g
  have hm := (m.field hs).comp (Smooth.left g⁻¹)
  have lim : Tendsto (fun y => g⁻¹ * H.coord.symm y) (𝓝 h) (𝓝 1) := by
    simpa [g,H.chart,Pi.mul_def] using
      ((continuous_const (y := g⁻¹)).mul H.chart.symm.continuous).tendsto h
  refine (ContDiff.contDiffAt hm (x := h)).congr_of_eventuallyEq ?_
  filter_upwards [lim.eventually eq] with y hy
  simpa only [mul_inv_cancel_left,Function.comp_def] using hy

theorem Fits.diff (m : Models K v) (u : Fits K v f) :
    Fits K (fun s => D (v s)) (D f) := by
  intro g
  obtain ⟨s,hs,eq⟩ := u g
  refine ⟨s,hs,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr eq] with h hh
  apply ContinuousLinearMap.ext
  intro x
  have lim : Tendsto (fun r : ℝ => h * e.exp (r • x)) (𝓝 0) (𝓝 h) := by
    have hc : Continuous (fun r : ℝ => h * e.exp (r • x)) := by fun_prop
    simpa only [zero_smul,e.zero,mul_one] using hc.tendsto 0
  apply ((u.field m).deriv (g*h) x).unique
  refine ((m.field hs).deriv h x).congr_of_eventuallyEq ?_
  filter_upwards [lim.eventually hh] with r hr
  simpa only [mul_assoc] using hr


theorem Models.bound (m : Models K v) (k : IsCompact K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ f, Fits K v f → ∀ g, ‖f g‖ ≤ B := by
  have hc : ContinuousOn (fun s => v s 1) K := by
    intro s hs
    exact ((m s hs 0).comp s (contDiffAt_id.prodMk contDiffAt_const)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := k.exists_bound_of_continuousOn hc
  refine ⟨max 1 B,le_max_left _ _,fun f u g => ?_⟩
  obtain ⟨s,hs,eq⟩ := u g
  rw [show f g = v s 1 by simpa using eq.self_of_nhds]
  exact (hB _ hs).trans (le_max_right _ _)

theorem Models.jets (m : Models K v) (k : IsCompact K) (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ f, Fits K v f → Jets n B f := by
  induction n generalizing E with
  | zero => exact m.bound k
  | succ n ih =>
    obtain ⟨b,hb,u⟩ := m.bound k
    obtain ⟨c,_,w⟩ := ih m.diff
    exact ⟨max b c,hb.trans (le_max_left _ _),fun f hf =>
      ⟨fun g => (u f hf g).trans (le_max_left _ _),
       (w _ (hf.diff m)).mono (le_max_right _ _)⟩⟩


end QINilpotent.PaperI.Examples.Heis
