module

public import QINilpotent.PaperII.ActualWeights.Shift

/-! The sign of a Cartan integer forces the corresponding move in the actual quotient. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {C : Chain L n} {N : Submodule ℝ L}
    {ι : Type*} [DecidableEq ι] [Fintype ι] {d : Listing (fullGroup H.horizontal) Y μ ι}
    {a₀ : Option ι → ℤ} {m : Model H W}
    {a b : Option ι → ℤ} {o l : ι} {z w : W} {P : Submodule ℝ W}
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem diagonal (p : 0 < a none) (h : z ∈ s₀.fibre a) (o : ι) :
    ((s₀.down o)†) (s₀.down o z) = s₀.down o (((s₀.down o)†) z) -
      (Serre.mark d.matrix (some o) a : ℝ) • z := by
  have v := m.ρ.d_br d.closed (d.raising o).1 (d.lowering o).1.1
  rw [(d.lowering o).sl2 d.toChamber (d.ne o),m.ρ.d_adj] at v
  have k := apply_br v.symm z
  rw [mem_weight_rep.mp (s₀.character p h) _,d.label_mark,neg_smul,← sub_eq_add_neg] at k
  exact k

theorem sizes (p : 0 < a none) (h : z ∈ s₀.fibre a) (o : ι) :
    ‖s₀.down o z‖ ^ 2 = ‖((s₀.down o)†) z‖ ^ 2 -
      (Serre.mark d.matrix (some o) a : ℝ) * ‖z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,← ContinuousLinearMap.adjoint_inner_left,
    s₀.diagonal p h,inner_sub_left,← ContinuousLinearMap.adjoint_inner_right,
    real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]

theorem descend (p : 0 < a none) (h : z ∈ s₀.fibre a) (v : z ≠ 0)
    (k : Serre.mark d.matrix (some o) a < 0) : s₀.down o z ≠ 0 := by
  intro b
  have g := s₀.sizes p h o
  rw [b,norm_zero,zero_pow (by decide : 2 ≠ 0)] at g
  exact (sub_pos.mpr ((mul_neg_of_neg_of_pos (by exact_mod_cast k)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr v))).trans_le (sq_nonneg _))).ne g

theorem ascend (p : 0 < a none) (h : z ∈ s₀.fibre a) (v : z ≠ 0)
    (k : 0 < Serre.mark d.matrix (some o) a) : ((s₀.down o)†) z ≠ 0 := by
  intro b
  have g := s₀.sizes p h o
  rw [b,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_sub] at g
  exact (sq_nonneg _).not_gt (g.trans_lt (neg_neg_of_pos
    (mul_pos (by exact_mod_cast k) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr v)))))

end Spectrum

end QINilpotent.PaperII.Higher
