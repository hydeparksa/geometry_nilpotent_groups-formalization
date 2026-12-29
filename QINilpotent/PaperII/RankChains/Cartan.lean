module

public import QINilpotent.PaperII.RankOne.Test

/-! The ordinary degree and coroot eigenvalue determine the full weight in rank one. -/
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

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)
variable {h : Words e i c σ q}

noncomputable def label (μ α : T →ₗ[ℝ] ℝ) (j : ℕ) (s : ℝ) : T →ₗ[ℝ] ℝ :=
  (j:ℝ) • μ + ((s - j * μ (coroot α))/2) • α

include d in
theorem label_value (μ : T →ₗ[ℝ] ℝ) (j k : ℕ) (s : ℝ) :
    (label μ α j s + k • α) (coroot α) = s + 2*k := by
  simp only [label,← Nat.cast_smul_eq_nsmul ℝ,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,coroot_value d.ne]
  ring

include d in
theorem scalar (g : Generated (fullGroup H.horizontal) Y μ) (hz : α Z = 0) (x : V) :
    Z.val x = μ Z • x := by
  have a : x ∈ Submodule.span ℝ (vectors (fullGroup H.horizontal) μ
      (nodes (fullGroup H.horizontal) Y)) := by rw [g.words]; trivial
  induction a using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨β,m⟩ := hy
    rw [mem_hSpace.mp m.weight Z]
    have eq : β Z = μ Z := by
      induction m with
      | start => rfl
      | @lower ν x γ X s a b ih =>
        have e : γ ∈ positive (fullGroup H.horizontal) Y := a.1
        rw [d.single,Set.mem_singleton_iff] at e
        rw [LinearMap.sub_apply,e,hz,sub_zero,ih]
    rw [eq]
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,a,b,smul_add]
  | smul _ _ _ a => rw [map_smul,a,smul_comm]

theorem perpendicular (g : Generated (fullGroup H.horizontal) Y μ)
    (h : Words e i c σ q) (hz : α Z = 0) (z : classes H q n j) :
    (representation d.polar h n j).d Z.val z = ((j:ℝ)*μ Z) • z := by
  apply Face.scalar_derivative (j := j)
  intro t
  have a : flow Z.val t = Real.exp (t*μ Z) • 1 :=
    ContinuousLinearMap.ext fun x => flow_eigen (d.scalar g hz x) t
  rw [a,Face.scalar_class d.polar h (Real.exp_pos _)]

theorem class_weight (g : Generated (fullGroup H.horizontal) Y μ) (h : Words e i c σ q)
    {z : classes H q n j} :
    z ∈ weight ((representation d.polar h n j).axis T) (label μ α j t + k • α) ↔
      (representation d.polar h n j).act (flow (coroot α).val 1) z =
        Real.exp (t + 2*k) • z := by
  constructor
  · intro a
    rw [Rep.eigen _ d.closed (d.torus.le (coroot α).property) (mem_weight_rep.mp a (coroot α)),
      one_mul,d.label_value]
  intro a
  apply WallSpectrum.full_weight d.ne
  · intro Z hZ
    rw [d.perpendicular g h hZ]
    simp only [label,LinearMap.add_apply,LinearMap.smul_apply,hZ,smul_zero,add_zero,smul_eq_mul,mul_zero]
  rw [d.label_value]
  apply WallSpectrum.flow_derivative d.closed d.torus (t := 1) one_ne_zero
  rwa [one_mul]

end Data

end QINilpotent.PaperII.RankOne
