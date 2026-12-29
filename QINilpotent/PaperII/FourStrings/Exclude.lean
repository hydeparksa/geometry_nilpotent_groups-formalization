module

public import QINilpotent.PaperII.FourStrings.Fixed
public import QINilpotent.PaperII.FourStrings.Nonzero

/-! The loss has height three. On a proper commuting face the resulting non-zero highest relation contradicts the loss theorem. -/
@[expose] public section
namespace QINilpotent.PaperII.Images
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Higher
open Higher.ShortString SymbolTest

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {x y z : V} {A X : V →L[ℝ] V}
variable {P Q : V →L[ℝ] V} {γ ξ η : T →ₗ[ℝ] ℝ} {J : Set (T →ₗ[ℝ] ℝ)}

namespace Four
variable (d : Four (fullGroup H.horizontal) Y μ x α β P Q)
include d

theorem not_simple : α+β+α ∉ nodes (fullGroup H.horizontal) Y := by
  intro b
  obtain ⟨Z,t⟩ := outside d.frame.toChamber (Set.empty_subset _)
  have e := t.unit _ b (by simp)
  rw [LinearMap.add_apply,LinearMap.add_apply,t.unit _ d.mark.node (by simp),
      t.unit _ d.long (by simp)] at e
  norm_num at e

theorem excluded (u : Path.Commutes e i (piece μ {α,β})) (v : piece μ {α,β} ≠ ⊤)
    (b : Descent H Y μ) (q : Quadratic H Y μ) : False := by
  have j : ({α,β} : Set _) ⊆ nodes (fullGroup H.horizontal) Y :=
    Set.insert_subset d.mark.node (Set.singleton_subset_iff.mpr d.long)
  obtain ⟨Z,o,z,p⟩ := d.frame.proper_positive j v
  apply d.not_simple
  apply b.highest q d.pure (d.cycle u) d.fixed d.tensor_ne
  refine ⟨Z,z,?_⟩
  rw [LinearMap.add_apply,LinearMap.add_apply,o.vanish α (by simp),o.vanish β (by simp)]
  linarith

end Four

end QINilpotent.PaperII.Images
