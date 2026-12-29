module

public import QINilpotent.PaperII.MarkedPath.Trials

/-! Two distinct full weights force a root by the wall theorem. This excludes every orthogonal vector end, including the middle of the three-node path. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
namespace Frame
variable (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    [facts : WallFacts r₀]
include f r₀
variable {ρ ψ τ ζ : T →ₗ[ℝ] ℝ}
variable (s₀ : Stem (fullGroup H.horizontal) Y μ α J γ η)
include s₀

theorem forced (j : I ⊆ nodes (fullGroup H.horizontal) Y) (k : α ∈ I)
    (t : Trial μ α I (η+ξ+η)) (l : ∀ δ ∈ I, factor δ ≤ factor α)
    (u : Wall.Full I (η+ξ)) (m : μ-(η+ξ) ∈ hWeights T) (v : ξ (coroot η) = -2) :
    -ξ ∈ adjointWeights (fullGroup H.horizontal) T := by
  apply s₀.return_root v
  apply f.two_full r₀ j (f.trial_commutes r₀ j k s₀.marked t l) s₀.marked k t.full
    (s₀.return_step m v) u m
  exact fun e => (ne_of_positive s₀.root) (add_left_cancel (e.trans (add_zero _).symm))

theorem no_short_end (v : β ∈ nodes (fullGroup H.horizontal) Y) (n : β ∉ J)
    (e : Bond γ β 1 2) : False := by
  have t := s₀.scale v e
  norm_num at t
  have l := (insert_full s₀.full β).add (AddSubmonoid.subset_closure (mem_insert β J))
  rw [add_assoc] at l
  apply f.reduced v
  apply f.forced r₀ s₀ (insert_subset v s₀.subset) (mem_insert_of_mem _ s₀.start)
    (s₀.short_trial v n e) _ l (s₀.short_step v n e)
  · rw [LinearMap.add_apply,(s₀.final_pair v n e).left]; norm_num
  rintro δ (rfl|m)
  · linarith [s₀.pos]
  exact (s₀.lengths _ m).le

theorem no_fork (v : β ∈ nodes (fullGroup H.horizontal) Y) (n : β ∉ J)
    (e : Bond γ β 1 1) (w : δ ∈ nodes (fullGroup H.horizontal) Y) (k : δ ∉ J)
    (h : Bond γ δ 1 1) (d : β ≠ δ) : False := by
  have o := f.outer s₀.end_node w v (h.negative one_pos s₀.end_ne)
    (e.negative one_pos s₀.end_ne) d.symm
  have l := insert_full (insert_full s₀.full β) δ
  rw [add_assoc] at l
  apply f.no_sum v w (by rwa [sharp_symm])
  apply f.forced r₀ s₀ (insert_subset w (insert_subset v s₀.subset))
    (mem_insert_of_mem _ (mem_insert_of_mem _ s₀.start)) (s₀.fork_trial v n e w k h o)
    _ l (s₀.fork_step v n e w k h o)
  · rw [LinearMap.add_apply,(s₀.final_pair v n e).left,(s₀.final_pair w k h).left]; norm_num
  rintro ρ (rfl|rfl|m)
  · exact (s₀.same w h).le
  · exact (s₀.same v e).le
  exact (s₀.lengths _ m).le

end Frame

end QINilpotent.PaperII.Higher
