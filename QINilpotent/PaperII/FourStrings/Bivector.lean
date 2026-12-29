module

public import QINilpotent.PaperII.FourStrings.Raise

/-! The alternating tensor on the four vectors has loss twice the short root plus the long root. -/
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

noncomputable def tensor (_d : Four (fullGroup H.horizontal) Y μ x α β P Q) : Chain L 2 :=
  SymbolLoss.pair (i x) (i (P (Q (P x)))) - SymbolLoss.pair (i (P x)) (i (Q (P x)))

theorem pair_pure (a : Letter H μ 0 ξ (i x)) (b : Letter H μ 0 η (i y)) :
    Pure H μ 2 (ξ+η) (SymbolLoss.pair (i x) (i y)) :=
  (point_letter b).insert a

theorem pure_sub {u v : Chain L 2} (a : Pure H μ 2 δ u) (b : Pure H μ 2 δ v) :
    Pure H μ 2 δ (u - v) := by
  refine ⟨fun r hr w => ?_,fun Z => ?_⟩
  · change u _ - v _ = r^2 • (u w - v w)
    rw [a.1 r hr,b.1 r hr,smul_sub]
  rw [map_sub (pushChain (toral H μ Z) 2),a.2,b.2]
  exact (smul_sub _ u v).symm

theorem pure : Pure H μ 2 (α+β+α) d.tensor := by
  have g := d.frame.toGenerated
  have a := pair_pure (letter_of_weight g d.frame.top) (letter_of_weight g d.weight₃)
  have b := pair_pure (letter_of_weight g d.weight₁) (letter_of_weight g d.weight₂)
  rw [show μ-μ+(μ-(μ-α-β-α)) = α+β+α by abel] at a
  rw [show μ-(μ-α)+(μ-(μ-α-β)) = α+β+α by abel] at b
  exact pure_sub a b

theorem cycle (u : Path.Commutes e i (piece μ {α,β})) : Cycle e d.tensor := by
  have m : α ∈ AddSubmonoid.closure ({α,β} : Set _) :=
    AddSubmonoid.subset_closure (Set.mem_insert _ _)
  have n : β ∈ AddSubmonoid.closure ({α,β} : Set _) :=
    AddSubmonoid.subset_closure (by simp)
  have a := start_le μ {α,β} d.frame.top
  have b := Parabolic.preserves m d.one.1 _ a
  have c := Parabolic.preserves n d.two.1 _ b
  have v := Parabolic.preserves m d.one.1 _ c
  apply (cycle_iff H).mpr
  rw [tensor,map_sub (boundaryMap H 1),pair_boundary H,pair_boundary H,u _ a _ v,u _ b _ c,sub_self]

end Four

end QINilpotent.PaperII.Images
