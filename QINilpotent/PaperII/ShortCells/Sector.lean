module

public import QINilpotent.PaperII.ShortSlice.Peak

/-! The two gradings on ordinary chains and the weighted exterior factor. The total coroot value is t, independent of the short and long heights of the tuple. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering RankOne
open RankOne.Data (label)

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n}
    {m l : ℕ} {ξ : L →L[ℝ] ℝ}
    {f : Alt U (Chain L n) k} {g : Alt U (Chain L (n+1)) k}

namespace Parameters
variable (d : Parameters (fullGroup H.horizontal) Y α U)

noncomputable def cells (j : ℕ) (t : ℝ) (n k : ℕ) :=
  d.equivariant (E := Chain L n) (fun X => pushChain (extend H X) n)
    (fun l => sector H α j (t + 2*l) n) k

include d in
theorem axis_mem : flow (coroot α).val 1 ∈ operators (fullGroup H.horizontal) :=
  d.closed.line (d.torus.le (coroot α).property) 1

include d in
theorem axis_bracket (v w : L) :
    axis H α (e.ad v w) = e.ad (axis H α v) (axis H α w) := by
  obtain ⟨a,m,b⟩ := d.axis_mem
  unfold axis
  rw [← b]
  exact Homology.bracket (extend_realises H m) _ _


theorem homology_test [FiniteDimensional ℝ U] (h : Words e i c σ q)
    (p : 0 < ν (coroot α))
    (nz : alternating (d.space (representation d.polar h n j) ν) ≠ 0) :
    positiveTest H (fullGroup H.horizontal) := by
  obtain ⟨z,a⟩ := d.peak_of_sum p nz
  exact ray_test d.polar (.self _) (tested d.polar h n j) d.torus d.regular
    (d.ray a) (d.nonnegative a) ⟨coroot α,d.in_derived,p⟩

end Parameters

end QINilpotent.PaperII.Short
