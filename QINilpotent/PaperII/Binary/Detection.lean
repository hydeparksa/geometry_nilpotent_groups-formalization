module

public import QINilpotent.PaperII.Binary.Jacobi

/-! The first kernel detects a non-central entry in every binary string. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : ℕ} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {l m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)
    (h : Summit (fullGroup H.horizontal) Y μ x)


include d h

theorem entry_detect (p : finrank ℝ U = 1) (a : ‖a₁‖ = 1) (w : μ (coroot α) = q)
    (f : H.tensor.first = ⊥)
    (z : ∀ j ≤ q, ∀ k ≤ q, e.ad (i x) (d.entry x a₁ j k) = 0) : False := by
  apply h.nonzero
  rw [← Submodule.mem_bot (R := ℝ),← f,H.tensor.mem_first]
  intro y v
  refine d.rung_induction h p a w (P := fun l => H.tensor.T x l v = 0)
    ?_ (by simp) (by intros; simp_all only [map_add,LinearMap.add_apply,add_zero])
    (by intros; simp_all only [map_smul,LinearMap.smul_apply,smul_zero]) y
  intro j hj
  refine d.rung_induction h p a w (P := fun l => H.tensor.T x (d.rung x a₁ j) l = 0)
    (z j hj) (by simp) (by intro b c g k; rw [map_add,g,k,zero_add])
    (by intro r b g; rw [map_smul,g,smul_zero]) v

theorem binary_large [FiniteDimensional ℝ U] (p : finrank ℝ U = 1) (w : μ (coroot α) = q)
    (f : H.tensor.first = ⊥) (b : 3 ≤ q) (c : q ≠ 4) :
    positiveTest H (fullGroup H.horizontal) := by
  by_contra bad
  obtain ⟨u,a⟩ := d.parameter
  have t : ∃ n, Even n ∧ n < q ∧ q ≤ n + 2 ∧ q + 1 ≤ 2*n := by
    refine ⟨(q-1)/2 * 2,?_,by omega,by omega,by omega⟩
    rw [Nat.even_iff]
    omega
  obtain ⟨n,s,t,n₁,n₂⟩ := t
  exact d.entry_detect h p a w f (fun _ g _ l => d.entry_central h p a w bad s t n₁ n₂ g l)

end Data

end QINilpotent.PaperII.RankOne
