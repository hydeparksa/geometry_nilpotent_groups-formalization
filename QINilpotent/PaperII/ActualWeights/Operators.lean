module

public import QINilpotent.PaperII.ActualWeights.Stable

/-! Both simple root operators of the subsystem preserve the horizontal face. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}
    {ι κ : Type*} {j l k₀ : ι}
namespace Listing
variable (d : Listing M D μ ι)

noncomputable def lower (j : ι) := Classical.choose (Strings.unit_exists (d.node j).1)

theorem lowering (j : ι) : UnitLowering M (d.root j) (d.lower j) :=
  Classical.choose_spec (Strings.unit_exists (d.node j).1)

theorem raising (j : ι) : (d.lower j)† ∈ rootSpace M T (d.root j) := by
  simpa only [neg_neg] using d.torus.adj_root d.closed d.polar (d.lowering j).1

theorem lower_face (j : ι) : d.lower j ∈ preserving d.face :=
  Parabolic.preserves (AddSubmonoid.subset_closure (mem_range_self j)) (d.lowering j).1

theorem raise_face (j : ι) : (d.lower j)† ∈ preserving d.face := by
  obtain ⟨H,z⟩ := outside d.toChamber d.subset
  intro x h
  refine face_induction (motive := fun v => ((d.lower j)†) v ∈ d.face) h ?_
    (by rw [map_zero]; exact Submodule.zero_mem _) ?_
  · intro ν a v u
    have m := root_shift (d.raising j) u
    by_cases b : ((d.lower j)†) v = 0
    · rw [b]; exact Submodule.zero_mem _
    have w := mem_weights.mpr ⟨_,m,b⟩
    refine in_piece (((d.exposes z).on_face _ w).mpr ?_).2 m
    rw [LinearMap.add_apply,z.vanish _ (mem_range_self j),add_zero]
    exact ((d.exposes z).on_face _ a.1).mp a
  intro u v p q
  rw [map_add]
  exact Submodule.add_mem _ p q

end Listing

end QINilpotent.PaperII.Higher
