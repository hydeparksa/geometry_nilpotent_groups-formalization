module

public import QINilpotent.PaperII.RankFixed.Deletion

/-! Use the word metric to choose a dual of a fixed line, respecting both degrees and all compact symmetries. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering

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

structure Line (H : Stratified e D i c) (Y : T) (α : T →ₗ[ℝ] ℝ)
    (j : ℕ) (t : ℝ) (u : L) : Prop where
  live : u ≠ 0
  degree : ∀ a : ℝ, 0 < a → D.linear e a u = a^j • u
  eigen : axis H α u = Real.exp t • u
  fixed : ∀ X ∈ operators (Mstar (fullGroup H.horizontal) Y), extend H X u = u

structure Pairing (H : Stratified e D i c) (Y : T) (α : T →ₗ[ℝ] ℝ)
    (j : ℕ) (t : ℝ) (u : L) (ξ : L →L[ℝ] ℝ) : Prop extends Line H Y α j t u where
  dual : ξ u = 1
  scales : ∀ a : ℝ, 0 < a → ξ.comp (D.linear e a) = a^j • ξ
  acts : ξ.comp (axis H α) = Real.exp t • ξ
  fixes : ∀ X ∈ operators (Mstar (fullGroup H.horizontal) Y), ξ.comp (extend H X) = ξ

theorem dual (p : PolarGroup (fullGroup H.horizontal)) (nu : u ≠ 0) :
    ∃ ξ : L →L[ℝ] ℝ, ξ u = 1 ∧ ∀ X ∈ operators (fullGroup H.horizontal), ∀ r : ℝ,
      extend H (X†) u = r • u → ξ.comp (extend H X) = r • ξ := by
  obtain ⟨W,ng,ip,fd,⟨m⟩⟩ := model_exists p
  let z := m.map.symm u
  let c : ℝ := ⟪z,z⟫⁻¹
  have nz : z ≠ 0 := (map_ne_zero_iff _ m.map.symm.injective).mpr nu
  let ξ := c • (innerSL ℝ z).comp m.map.symm.toLinearMap.toContinuousLinearMap
  have b (X) (a : X ∈ operators (fullGroup H.horizontal)) (x : L) :
      m.map.symm (extend H X x) = m.ρ.act X (m.map.symm x) :=
    m.map.symm_apply_eq.mpr (by rw [← m.intertwine a,m.map.apply_symm_apply])
  refine ⟨ξ,inv_mul_cancel₀ (real_inner_self_pos.mpr nz).ne',?_⟩
  intro X a r h
  have l := b _ (adj_mem p a) u
  rw [h,map_smul,m.ρ.adj] at l
  apply ContinuousLinearMap.ext
  intro y
  change c * ⟪z,m.map.symm (extend H X y)⟫ = r * (c * ⟪z,m.map.symm y⟫)
  rw [b _ a,← ContinuousLinearMap.adjoint_inner_left,show ((m.ρ.act X)†) z = r • z from l.symm,
    real_inner_smul_left,mul_left_comm]

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)
include d

theorem pairing (h : Line H Y α j t u) : ∃ ξ, Pairing H Y α j t u ξ := by
  obtain ⟨ξ,f,b⟩ := dual d.polar h.live
  refine ⟨ξ,h,f,?_,?_,?_⟩
  · intro a ha
    rw [← extend_dilation H ha]
    apply b _ (scalar_blocks H _ ha)
    rw [adj_smul,ContinuousLinearMap.adjoint_one,extend_dilation H ha,h.degree a ha]
  · apply b _ d.axis_mem
    rw [adj_flow,d.torus.sym (coroot α).property]
    exact h.eigen
  intro X m
  have g := b X (mem_K.mp (mem_Mstar.mp m).1.orthogonal).1 1
    (by rw [h.fixed _ (adj_Mstar m),one_smul])
  rwa [one_smul] at g

end Data

end QINilpotent.PaperII.RankOne
