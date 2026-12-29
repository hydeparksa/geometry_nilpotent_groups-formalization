module

public import QINilpotent.PaperII.WallSpectrum.Support

/-! Raising operators either leave the exposed face or increase the wall weight. -/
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
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L}

namespace Setting
variable (d : Setting H Y μ α θ)
include d

theorem line_pos (hβ : β ∈ positive (fullGroup H.horizontal) Y)
    (z : Outside (fullGroup H.horizontal) Y {α} Z) (hz : β Z = 0) : 0 < β (coroot α) := by
  obtain ⟨l,hl⟩ := AddSubmonoid.mem_closure_singleton.mp
    ((z.exact (simple_loss d.toChamber hβ)).2 hz)
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hl
  have hn : l ≠ 0 := by
    rintro rfl
    simp at hl
    exact ne_of_positive hβ hl.symm
  rw [← hl,LinearMap.smul_apply,smul_eq_mul,coroot_value d.ne]
  positivity

theorem derived_coroot : (coroot α).val ∈ derived (alg (fullGroup H.horizontal)) := by
  obtain ⟨X,hx,nx⟩ := mem_adjointWeights.mp d.node.1.2
  exact Submodule.smul_mem _ (factor α)⁻¹ (sharp_derived d.torus d.closed d.polar hx nx)

theorem positive_coroot (h : 0 < value μ α θ j ν) : 0 < ν (coroot α) := by
  unfold value at h
  linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) j) (sub_nonpos.mpr d.bound)]

theorem raises (f : Frame H μ α θ p w) (h : Words e i c σ q)
    {u : classes H q n j}
    (hu : u ∈ weight ((representation d.polar h n j).axis T) (lossWeight μ α j k))
    (max : value μ α θ j (lossWeight μ α j k) = ∑ j, w j)
    (hx : X ∈ rootSpace (fullGroup H.horizontal) T β) (hy : 0 < β Y) :
    (representation d.polar h n j).d X u = 0 := by
  by_contra ne
  have nx : X ≠ 0 := by rintro rfl; rw [map_zero] at ne; exact ne rfl
  have b : β ∈ positive (fullGroup H.horizontal) Y :=
    ⟨hy,mem_adjointWeights.mpr ⟨X†,d.torus.adj_root d.closed d.polar hx,by
      intro z
      apply nx
      rw [← ContinuousLinearMap.adjoint_adjoint X,z,map_zero]⟩⟩
  obtain ⟨Z,z⟩ := outside d.toChamber (singleton_subset_iff.mpr d.node)
  have he := Rep.shift d.torus d.closed hx hu
  have eq : lossWeight μ α j k Z = (j:ℝ) * μ Z := by
    rw [lossWeight,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      z.vanish α rfl,smul_zero,sub_zero,smul_eq_mul]
  have hZ : β Z = 0 := by
    have le := Face.weight_bound d.polar h d.torus (d.exposes z) he ne
    rw [LinearMap.add_apply,eq] at le
    exact le_antisymm (by linarith) (z.exact (simple_loss d.toChamber b)).1
  have le := d.bound_class f h z he (by rw [LinearMap.add_apply,eq,hZ,add_zero]) ne
  rw [← max,value,value,LinearMap.add_apply] at le
  linarith [d.line_pos b z hZ]

end Setting

end QINilpotent.PaperII.WallSpectrum
