module

public import Mathlib.Geometry.Manifold.SmoothApprox

/-! Approximate a section and its left inverse so that their composite
is uniformly close to the identity on the prescribed compact set. -/
@[expose] public section
namespace QINilpotent.PaperII.Section
open Module Filter Topology Set Metric
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {s F g h : L → L} {χ ψ η : L → ℝ} {x y : L} {r : ℝ}

theorem approximate (hs : Continuous s) (hF : Continuous F)
    {K : Set L} (c : IsCompact K) (e : ∀ z ∈ K, F (s z) = z)
    {ε : ℝ} (p : 0 < ε) (q : 0 < r) :
    ∃ g h : L → L, ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ h ∧
      (∀ z, dist (g z) (s z) < r) ∧ (∀ z ∈ K, dist (h (g z)) z < ε) := by
  obtain ⟨h,hh,dh,_⟩ := hF.exists_contDiff_approx ⊤ continuous_const (fun _ => half_pos p)
  obtain ⟨δ,pδ,d⟩ := mem_uniformity_dist.mp ((c.image hs).uniformContinuousAt_of_continuousAt
    h (fun _ _ => hh.continuous.continuousAt) (dist_mem_uniformity (half_pos p)))
  obtain ⟨g,hg,dg,_⟩ := hs.exists_contDiff_approx ⊤ continuous_const
    (fun _ => lt_min q pδ)
  refine ⟨g,h,hg,hh,fun z => (lt_min_iff.mp (dg z)).1,fun z hz => ?_⟩
  have a : dist (h (s z)) (h (g z)) < ε / 2 :=
    d (show dist (s z) (g z) < δ by rw [dist_comm]; exact (lt_min_iff.mp (dg z)).2)
      (mem_image_of_mem s hz)
  have b : dist (h (s z)) (F (s z)) < ε / 2 := dh _
  rw [e z hz] at b
  rw [dist_comm] at a
  exact (dist_triangle _ (h (s z)) _).trans_lt (by linarith)

end QINilpotent.PaperII.Section
