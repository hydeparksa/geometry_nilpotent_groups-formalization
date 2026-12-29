module

public import QINilpotent.PaperII.ShortRoot.Neutral

/-! The transpose of the parameter bracket projects the mixed bracket to the lowering algebra. This removes the negative entries before the triangular argument. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul RankOne

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}


namespace Parameters
variable (d : Parameters M D α U)

variable {I J : Type*} [Fintype I] [Fintype J] {m : J → V →L[ℝ] V}
    {b : OrthonormalBasis I ℝ U} {r : I → ℕ} {l : ℕ}

theorem component (u v w : U) : ⟪v,d.bracket u w⟫ =
    frob (br ((d.lower u)†) (d.lower v)) (d.lower w) := by
  rw [← d.inner,d.lower_bracket,frob_br,ContinuousLinearMap.adjoint_adjoint]

theorem project_lower (b : OrthonormalBasis I ℝ U)
    (h : br ((d.lower u)†) (d.lower v) ∈ lowering M D) :
    d.lower (Exterior.transpose b d.bracket u v) = br ((d.lower u)†) (d.lower v) := by
  rw [← d.range] at h
  obtain ⟨w,e⟩ := h
  unfold Exterior.transpose
  simp_rw [d.component,← e,d.inner,real_inner_comm _ w]
  rw [b.sum_repr']

theorem project_zero (b : OrthonormalBasis I ℝ U)
    (h : br ((d.lower u)†) (d.lower v) ∈ rootSpace M T 0) :
    Exterior.transpose b d.bracket u v = 0 := by
  unfold Exterior.transpose
  apply Finset.sum_eq_zero
  intro i _
  rw [d.component,d.torus.raising_orthogonal h (le_refl 0) (d.member _),zero_smul]

theorem root_mixed (p : u ∈ d.band n) (q : v ∈ d.band l) :
    br ((d.lower u)†) (d.lower v) ∈ rootSpace M T (n • α - l • α) := by
  have t := root_bracket d.closed (d.torus.adj_root d.closed d.polar (d.mem_band.mp p))
    (d.mem_band.mp q)
  rwa [neg_neg,← sub_eq_add_neg] at t

theorem negative (p : u ∈ d.band n) (q : v ∈ d.band l) (h : n < l) :
    br ((d.lower u)†) (d.lower v) ∈ lowering M D := by
  apply mem_lowering _ (d.root_mixed p q)
  rw [LinearMap.sub_apply,← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ,
    LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  exact sub_neg.mpr (mul_lt_mul_of_pos_right (by exact_mod_cast h) d.pos.1)

theorem perp (p : u ∈ d.band n) (q : v ∈ d.band l) (h : n < l) : ⟪v,u⟫ = 0 := by
  rw [← d.inner]
  apply d.torus.root_orthogonal _ (d.mem_band.mp q) (d.mem_band.mp p)
  intro e
  have t := LinearMap.congr_fun (neg_inj.mp e) D
  simp only [← Nat.cast_smul_eq_nsmul ℝ,LinearMap.smul_apply,smul_eq_mul] at t
  exact (mul_lt_mul_of_pos_right (show (n:ℝ) < l by exact_mod_cast h) d.pos.1).ne t.symm

theorem band_ad (h : A ∈ rootSpace M T 0) (p : u ∈ d.band n) : d.ad A u ∈ d.band n := by
  rw [d.mem_band,d.lower_ad h]
  simpa only [zero_add] using root_bracket d.closed h (d.mem_band.mp p)

end Parameters

end QINilpotent.PaperII.Short
