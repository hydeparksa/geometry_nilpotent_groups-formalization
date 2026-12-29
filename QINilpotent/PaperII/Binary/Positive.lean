module

public import QINilpotent.PaperII.Binary.Linear

/-! The test in the one-parameter case. -/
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
variable [FiniteDimensional ℝ U]

theorem binary_one (p : finrank ℝ U = 1) (w : μ (coroot α) = 1)
    (f : H.tensor.first = ⊥) : positiveTest H (fullGroup H.horizontal) := by
  by_cases z : d.column x 3 = 0
  · let b := stdOrthonormalBasis ℝ U
    refine d.closed_chain_test h b (n := 0) (d.binary_third h p w f) z (by norm_num [w]) ?_
    exact Finset.sum_eq_zero (fun r _ => d.binary_closed h w (b.orthonormal.1 r) z)
  exact d.longer h (by decide) z (by norm_num [w])

theorem binary_test (p : finrank ℝ U = 1) (f : H.tensor.first = ⊥)
    (nz : ∃ a b c, H.tensor.T a b c ≠ 0) : positiveTest H (fullGroup H.horizontal) := by
  obtain ⟨q,w⟩ := h.mark d.pos
  have t := d.mark_positive h
  by_cases e₁ : q = 1
  · exact d.binary_one h p (by simp [w,e₁]) f
  by_cases e₂ : q = 2
  · exact d.two_test h (by simp [w,e₂]) nz
  by_cases e₄ : q = 4
  · by_contra bad
    have r : μ (coroot α) = 4 := by simp [w,e₄]
    exact bad (d.quartic_test h r (d.column_one_zero h (by linarith) bad) nz)
  rw [w] at t
  have l : 0 < q := by exact_mod_cast t
  exact d.binary_large h p w f (by omega) e₄

omit h in
theorem parameter_pos : 0 < finrank ℝ U := by
  obtain ⟨u,n⟩ := d.parameter
  have : Nontrivial U := ⟨u,0,by intro v; simp [v] at n⟩
  exact finrank_pos

end Data

end QINilpotent.PaperII.RankOne
