module

public import QINilpotent.PaperII.RankString.First

/-! The bracket string and its transformation under the sign-normalised chamber group. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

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
    {C : Chain L n} {l m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)

noncomputable def column (x : V) : ℕ → U →ₗ[ℝ] L
  | 0 => i.comp (d.lowerOne x)
  | n+1 => (e.ad (i x)).toLinearMap.comp (column x n)

theorem column_zero (u : U) : d.column x 0 u = i (d.lower u x) := rfl

theorem column_step (u : U) (n : ℕ) :
    d.column x (n+1) u = e.ad (i x) (d.column x n u) := rfl

theorem column_degree (u : U) (n : ℕ) : d.column x n u ∈ stratum e i n := by
  induction n with
  | zero => exact mem_first_stratum _ _ _
  | succ n ih => exact mem_next_stratum x ih

theorem column_above (b : c ≤ n) : d.column x n = 0 := by
  apply LinearMap.ext
  intro u
  exact (Submodule.mem_bot ℝ).mp ((H.higher_zero b) ▸ d.column_degree (x := x) u n :
    d.column x n u ∈ (⊥ : Submodule ℝ L))

theorem column_after (h : d.column x n = 0) : d.column x (n+1) = 0 := by
  apply LinearMap.ext
  intro u
  rw [d.column_step,h,LinearMap.zero_apply,map_zero]

theorem column_change (p : Summit (fullGroup H.horizontal) Y μ x)
    (a : Based (fullGroup H.horizontal) Y μ α X) (u : U) (n : ℕ) :
    extend H X (d.column x n u) = d.column x n (d.change X u) := by
  have b := extend_lift H (subset_closure a.full)
  induction n with
  | zero =>
    rw [d.column_zero,d.column_zero]
    exact (b.first _).trans (congrArg i (by rw [d.cross a.chamber,a.top _ p.top]))
  | succ n ih =>
    rw [d.column_step,d.column_step]
    change (extend H X).toLinearMap _ = _
    rw [b.generator,a.top _ p.top]
    exact congrArg (e.ad (i x)) ih

end Data

end QINilpotent.PaperII.RankOne
