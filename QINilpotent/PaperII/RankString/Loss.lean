module

public import QINilpotent.PaperII.RankString.Eigen

/-! Twist the coroot flow by dilation to make the highest line neutral. The next level has logarithmic weight minus two. -/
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

noncomputable def lossMap (H : Stratified e D i c) (μ α : T →ₗ[ℝ] ℝ) :=
  D.linear e (Real.exp (-(μ (coroot α)))) * axis H α

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U) (h : Summit (fullGroup H.horizontal) Y μ x)

include d in
theorem loss_realised (μ : T →ₗ[ℝ] ℝ) : ∃ a, Realises H a (lossMap H μ α) := by
  let r := Real.exp (-(μ (coroot α)))
  have a : 0 < r := Real.exp_pos _
  have g : r • flow (coroot α).val 1 ∈ operators (fullGroup H.horizontal) := by
    simpa only [smul_mul_assoc,one_mul] using operators_mul (scalar_blocks H _ a) d.axis_mem
  obtain ⟨b,m,eq⟩ := g
  refine ⟨b,?_⟩
  rw [lossMap,axis,← extend_scalar H d.axis_mem a,← eq]
  exact extend_realises H m

include d in
theorem loss_first (p : (coroot α).val y = r • y) (μ : T →ₗ[ℝ] ℝ) :
    i y ∈ eig (lossMap H μ α) (r - μ (coroot α)) := by
  rw [mem_eig,lossMap,mul_apply_eq_comp,mem_eig.mp (d.axis_first p),map_smul,
    H.weight (mem_first_stratum _ _ _) (Real.exp_pos _),pow_one,smul_smul,← Real.exp_add,
    sub_eq_add_neg]

include d h in
theorem no_loss : i x ∈ eig (lossMap H μ α) 0 := by
  simpa only [sub_self] using d.loss_first (mem_hSpace.mp h.top (coroot α)) μ

include h in
theorem unit_loss (u : U) (n : ℕ) : d.column x n u ∈ eig (lossMap H μ α) (-2) := by
  obtain ⟨_,m⟩ := d.loss_realised μ
  have b := d.loss_first (d.first_weight h u) μ
  rw [sub_right_comm,sub_self,zero_sub] at b
  simpa only [mul_zero,zero_add] using d.column_eigen m (d.no_loss h) u b n

end Data

end QINilpotent.PaperII.RankOne
