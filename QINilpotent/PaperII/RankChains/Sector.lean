module

public import QINilpotent.PaperII.RankChains.Cartan

/-! The two degrees on CE chains. We record the real eigenvalue instead of its loss from the highest line. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut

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

noncomputable def axis (H : Stratified e D i c) (α : T →ₗ[ℝ] ℝ) :=
  extend H (flow (coroot α).val 1)

def grade (e : ExpChart G L) (D : Dilations G) (j n : ℕ) : Submodule ℝ (Chain L n) where
  carrier := {C | ∀ r : ℝ, 0 < r → pushChain (D.linear e r) n C = r^j • C}
  zero_mem' := fun _ _ => by rw [map_zero,smul_zero]
  add_mem' := by intro C E h g r a; rw [map_add,h r a,g r a,smul_add]
  smul_mem' := by intro s C h r a; rw [map_smul,h r a,smul_comm]

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem graded_iff : C ∈ grade e D j n ↔ chainWeight e D j C :=
  ⟨fun h r a => DFunLike.congr_fun (h r a),fun h r a => ContinuousLinearMap.ext (h r a)⟩

noncomputable def sector (H : Stratified e D i c) (α : T →ₗ[ℝ] ℝ) (j : ℕ) (t : ℝ) (n : ℕ) :=
  grade e D j n ⊓ level (axis H α) n t

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)

noncomputable def cells (j : ℕ) (t : ℝ) (n k : ℕ) :=
  d.equivariant (E := Chain L n) (fun X => pushChain (extend H X) n)
    (sector H α j (t + 2*k) n) k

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

end Data

end QINilpotent.PaperII.RankOne
