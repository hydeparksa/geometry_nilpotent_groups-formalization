module

public import QINilpotent.PaperII.RankString.Raising

/-! The string has total loss one at every ordinary degree. -/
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
    (h : Summit (fullGroup H.horizontal) Y μ x)

theorem column_eigen (b : Realises H a A) (p : i x ∈ eig A r)
    (u : U) (s : i (d.lower u x) ∈ eig A t) (n : ℕ) :
    d.column x n u ∈ eig A (n*r+t) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,zero_add]; exact s
  | succ n ih =>
    rw [d.column_step,show ((n+1:ℕ):ℝ)*r+t = r + (n*r+t) by push_cast; ring]
    exact ad_eig b p ih

include d in
theorem axis_realised : ∃ a, Realises H a (axis H α) := by
  obtain ⟨a,m,b⟩ := d.axis_mem
  rw [axis,← b]
  exact ⟨_,extend_realises H m⟩

include d in
theorem axis_first (w : (coroot α).val y = t • y) : i y ∈ eig (axis H α) t := by
  rw [mem_eig,axis]
  have z := (extend_flow H (d.torus.le (coroot α).property) 1).first y
  change extend H _ (i y) = i _ at z
  rw [z,flow_eigen w,one_mul,map_smul]

include d h in
theorem summit_axis : i x ∈ eig (axis H α) (μ (coroot α)) :=
  d.axis_first (mem_hSpace.mp h.top (coroot α))

include h in
theorem column_axis (u : U) (n : ℕ) :
    d.column x n u ∈ eig (axis H α) (((n:ℝ)+1) * μ (coroot α) - 2) := by
  obtain ⟨_,b⟩ := d.axis_realised
  convert d.column_eigen b (d.summit_axis h) u (d.axis_first (d.first_weight h u)) n using 2
  ring

end Data

end QINilpotent.PaperII.RankOne
