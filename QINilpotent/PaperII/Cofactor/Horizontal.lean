module

public import QINilpotent.PaperII.Cofactor.Covariance
public import QINilpotent.PaperII.Forms.Unimodular

/-! The horizontal block and its signed cofactor. The signed
Jacobian is the determinant on the whole algebra. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified
open Module NNReal MeasureTheory Measure Filter Topology Metric Set
open scoped ContDiff
open Forms

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [LocallyCompactSpace G] [IsIsometricSMul G G] {F : G → G} {x : G}

omit [FiniteDimensional ℝ L] [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem horizontal_of_scale {Y : L} (hy : D.linear e 2 Y = (2 : ℝ) • Y) :
    i (H.first Y) = Y := by
  rw [H.incl_first]
  calc
    _ = ∑ j ∈ Finset.range (c+1), H.layer j Y := by
      symm
      apply Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))
      intro j _ hj
      by_contra hn
      have h := H.layer_scale j (by norm_num : (0 : ℝ) < 2) Y
      rw [hy,map_smul] at h
      have a : (2 : ℝ)^(0+1) = 2^(j+1) := by
        rw [pow_one]
        exact smul_left_injective ℝ hn h
      exact hj (Nat.succ.inj ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective a.symm))
    _ = Y := layer_sum H Y

noncomputable def pansuBlock (F : G → G) (x : G) : V →ₗ[ℝ] V :=
  H.first.comp ((pansu e D F x).toLinearMap.comp i)

noncomputable def signed (e : ExpChart G L) (D : Dilations G) (F : G → G) (x : G) :=
  (pansu e D F x).det

noncomputable def cofactorField (F : G → G) (Y : V) (x : G) :=
  H.first (adjugate (pansu e D F x) (i Y))

theorem block_incl (hf : LocallyLipschitz F) (x : G) (Y : V) :
    i (H.pansuBlock F x Y) = pansu e D F x (i Y) := by
  apply H.horizontal_of_scale (Y := pansu e D F x (i Y))
  rw [← H.pansu_graded hf x (by norm_num : (0 : ℝ) < 2),H.linear_first (by norm_num),map_smul]

theorem cofactor_incl (hf : LocallyLipschitz F) (x : G) (Y : V) :
    i (H.cofactorField F Y x) = adjugate (pansu e D F x) (i Y) := by
  apply H.horizontal_of_scale
  have ht : (D.linear e 2).det ≠ 0 := by
    rw [H.det_dilation (by norm_num)]
    positivity
  rw [adjugate_commute ht (H.pansu_graded hf x (by norm_num)),
    H.linear_first (by norm_num),adjugate_smul]

theorem block_cofactor (hf : LocallyLipschitz F) (x : G) (Y : V) :
    H.pansuBlock F x (H.cofactorField F Y x) = signed e D F x • Y := by
  apply H.injective
  rw [H.block_incl hf,H.cofactor_incl hf,mul_adjugate,map_smul]
  rfl

theorem block_bijective [FiniteDimensional ℝ V] (hf : LocallyLipschitz F)
    (hx : signed e D F x ≠ 0) : Function.Bijective (H.pansuBlock F x) := by
  have hj : Function.Injective (H.pansuBlock F x) := by
    intro v w h
    apply H.injective
    apply ((pansu e D F x).toLinearMap.equivOfDetNeZero hx).injective
    exact (H.block_incl hf x v).symm.trans ((congrArg i h).trans (H.block_incl hf x w))
  exact ⟨hj,LinearMap.injective_iff_surjective.mp hj⟩

theorem cofactor_regular [FiniteDimensional ℝ V] (hf : LocallyLipschitz F)
    (hx : signed e D F x ≠ 0) (Y : V) :
    H.cofactorField F Y x = signed e D F x •
      (LinearEquiv.ofBijective _ (H.block_bijective hf hx)).symm Y := by
  apply (H.block_bijective hf hx).1
  rw [H.block_cofactor hf,map_smul]
  exact congrArg (signed e D F x • ·)
    ((LinearEquiv.ofBijective _ (H.block_bijective hf hx)).apply_symm_apply Y).symm

end QINilpotent.PaperII.Stratified
