module

public import QINilpotent.PaperII.Neutral.Derivation
public import QINilpotent.PaperII.NeutralGroup.Conclusion
public import QINilpotent.PaperII.Face.Criterion

/-! Paper II §12, mult:neutral. The time-one operator of the derivation on a wall. -/
@[expose] public section
namespace QINilpotent.PaperII.WallSpectrum
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}

structure Setting (H : Stratified e D i c) (Y : T) (μ α : T →ₗ[ℝ] ℝ) (θ : ℝ) : Prop
    extends Generated (fullGroup H.horizontal) Y μ where
  node : α ∈ nodes (fullGroup H.horizontal) Y
  pos : 0 < θ
  bound : θ ≤ μ (coroot α) / 2

noncomputable def axis (μ α : T →ₗ[ℝ] ℝ) (θ : ℝ) :=
  Real.exp (θ - μ (coroot α) / 2) • flow (coroot α).val (1/2)

noncomputable def step (H : Stratified e D i c) (μ α : T →ₗ[ℝ] ℝ) (θ : ℝ) :=
  extend H (axis μ α θ)

noncomputable def value (μ α : T →ₗ[ℝ] ℝ) (θ : ℝ) (j : ℕ) (ν : T →ₗ[ℝ] ℝ) :=
  ν (coroot α) / 2 + (j:ℝ) * (θ - μ (coroot α) / 2)

noncomputable def lossWeight (μ α : T →ₗ[ℝ] ℝ) (j k : ℕ) :=
  (j:ℝ) • μ - (k:ℝ) • α

noncomputable abbrev wall (e : ExpChart G L) (i : V →ₗ[ℝ] L) (μ α : T →ₗ[ℝ] ℝ) :=
  leafSpace e i (piece μ {α})

namespace Setting

variable (d : Setting H Y μ α θ)
include d

theorem ne : α ≠ 0 := ne_of_positive d.node.1

theorem active : α ∈ Span.active (fullGroup H.horizontal) Y μ :=
  (d.active_iff d.node.1).mpr (by linarith [d.pos,d.bound])

theorem loss_value (j k : ℕ) : value μ α θ j (lossWeight μ α j k) = (j:ℝ) * θ - (k:ℝ) := by
  rw [value,lossWeight,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul,coroot_value d.ne]
  ring

theorem member : axis μ α θ ∈ operators (fullGroup H.horizontal) := by
  rw [axis,← one_mul (flow _ _),← smul_mul_assoc]
  exact operators_mul (scalar_blocks H _ (Real.exp_pos _))
    (d.closed.line (d.torus.le (coroot α).property) _)

theorem realises : ∃ a, Realises H a (step H μ α θ) := by
  obtain ⟨a,ma,eq⟩ := d.member
  exact ⟨a,by rw [step,← eq]; exact extend_realises H ma⟩

theorem horizontal (hx : x ∈ hSpace T ν) :
    i x ∈ Cut.eig (step H μ α θ) (value μ α θ 1 ν) := by
  obtain ⟨a,ma,eq⟩ := d.member
  rw [Cut.mem_eig,step,← eq]
  have z := (lifts (extend_realises H ma)).first x
  change extend H (operator a) (i x) = i (operator a x) at z
  rw [z,eq,axis,smul_apply,flow_eigen (mem_hSpace.mp hx _),map_smul,map_smul,smul_smul,
    ← Real.exp_add,value]
  push_cast
  ring_nf

end Setting

end QINilpotent.PaperII.WallSpectrum
