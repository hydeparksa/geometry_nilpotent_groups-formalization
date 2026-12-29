module

public import QINilpotent.PaperI.AuditUniform.Determinant

/-! A finite family of jets detects a compactly supported test up to a power of the mesh. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Uniform
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {b m : ℕ} {A B : ℝ} {K : Set L} {φ : Kernel e}

theorem finite_forms [FiniteDimensional ℝ L] (n : ℕ) :
    FiniteDimensional ℝ (L [×n]→L[ℝ] ℝ) := by
  let z := finBasis ℝ L
  let R : (L [×n]→L[ℝ] ℝ) →ₗ[ℝ] ((Fin n → Fin (finrank ℝ L)) → ℝ) :=
    ⟨⟨fun f α => f (fun i => z (α i)),fun _ _ => rfl⟩,fun _ _ => rfl⟩
  apply FiniteDimensional.of_injective R
  intro f g h
  have t : f.toMultilinearMap = g.toMultilinearMap :=
    Basis.ext_multilinear (fun _ => z) fun a => congrFun h a
  exact ContinuousMultilinearMap.ext fun v => congrArg (fun k => k v) t

abbrev Jet (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] (n : ℕ) :=
  ∀ j : Fin (n+1), L [×j.val]→L[ℝ] ℝ

theorem finite_jet [FiniteDimensional ℝ L] (n : ℕ) : FiniteDimensional ℝ (Jet L n) := by
  let _ : ∀ j : Fin (n+1), FiniteDimensional ℝ (L [×j.val]→L[ℝ] ℝ) := fun j => finite_forms _
  unfold Jet
  infer_instance

noncomputable def jets (e : ExpChart G L) (S : Finset L) (n : ℕ) :
    Kernel e →ₗ[ℝ] (S → Jet L n) where
  toFun ψ x j := iteratedFDeriv ℝ j.val (value ψ) x.val
  map_add' ψ χ := by
    funext x j
    exact iteratedFDeriv_add_apply ((value_smooth ψ).of_le (by simp)).contDiffAt
      ((value_smooth χ).of_le (by simp)).contDiffAt
  map_smul' c ψ := by
    funext x j
    exact iteratedFDeriv_const_smul_apply ((value_smooth ψ).of_le (by simp)).contDiffAt

theorem jets_bound (z : SmallTest m A φ) (S : Finset L) : ‖jets e S m φ‖ ≤ A :=
  (pi_norm_le_iff_of_nonneg z.nonneg).mpr fun _ =>
    (pi_norm_le_iff_of_nonneg z.nonneg).mpr fun j => z j.val (Nat.le_of_lt_succ j.isLt) _

theorem remainder {x y : L} {r : ℝ} (close : dist y x ≤ r) (z : SmallTest b A φ)
    (zero : ∀ j ≤ b, iteratedFDeriv ℝ j (value φ) x = 0)
    {j : ℕ} (le : j+m ≤ b) :
    ‖iteratedFDeriv ℝ j (value φ) y‖ ≤ A * r^m := by
  have hA := z.nonneg
  have hr := dist_nonneg.trans close
  induction m generalizing j y with
  | zero =>
    rw [pow_zero,mul_one]
    exact z _ le _
  | succ m ih =>
    have est (u : L) (hu : u ∈ closedBall x r) :
        ‖fderiv ℝ (iteratedFDeriv ℝ j (value φ)) u‖ ≤ A * r^m := by
      rw [norm_fderiv_iteratedFDeriv]
      exact ih hu (by omega)
    have t := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => (value_smooth φ).differentiable_iteratedFDeriv (m := j) (by simp) u)
      est (mem_closedBall_self hr) (mem_closedBall.mpr close)
    rw [zero j (by omega),sub_zero,← dist_eq_norm] at t
    rw [pow_succ,← mul_assoc]
    exact t.trans (mul_le_mul_of_nonneg_left close (by positivity))

theorem sample {r : ℝ} (hr : 0 ≤ r) {S : Finset L}
    (cover : ∀ x ∈ K, ∃ y ∈ S, dist x y ≤ r)
    (hs : Supported K φ) (z : SmallTest (b+m) A φ) (h : jets e S (b+m) φ = 0) :
    SmallTest b (A*r^m) φ := by
  apply SmallTest.of_support hs (mul_nonneg z.nonneg (pow_nonneg hr _))
  intro j hj x hx
  obtain ⟨y,hy,r⟩ := cover x hx
  exact remainder r z (fun k hk =>
    congrFun (congrFun h ⟨y,hy⟩) ⟨k,Nat.lt_succ_of_le hk⟩) (Nat.add_le_add_right hj _)

end QINilpotent.PaperI.Estimates.Uniform
