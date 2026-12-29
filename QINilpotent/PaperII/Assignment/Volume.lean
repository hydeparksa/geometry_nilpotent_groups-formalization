module

public import QINilpotent.PaperII.Forms.Adjugate

/-! Evaluate the contraction using an arbitrary embedding of the volume
vector. When its image is the target leaf the answer is the volume
multiplier times the inserted vector. When the retraction kills the
embedding the answer is zero, provided the form has positive degree. -/
@[expose] public section
namespace QINilpotent.PaperII.Assignment
open Module Filter Topology Set Metric MeasureTheory Measure NNReal
open scoped ContDiff

open Forms
variable {L M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {n : ℕ} (u : Basis (Fin (n+1)) ℝ M) (Y : M) (R : L →L[ℝ] M) (A : M →L[ℝ] L)

theorem volume_contraction :
    contract (simple (A ∘ u)) ((interior u Y).compContinuousLinearMap R) =
      A (cofactor u (R.comp A) Y) := by
  apply form_sep
  intro ξ
  rw [contract_eq,← ContinuousLinearMap.comp_apply,cofactor,contract_eq,
    simple_apply,simple_apply,wedge_apply,wedge_apply]
  rfl

theorem volume_hit (j : M →L[ℝ] L) (inj : Function.Injective A)
    (fix : ∀ x, j (R (A x)) = A x) :
    ∃ r : ℝ, r ≠ 0 ∧
      contract (simple (A ∘ u)) ((interior u Y).compContinuousLinearMap R) = r • j Y := by
  let Q := R.comp A
  have h : Function.Injective Q := fun x y hxy =>
    inj ((fix x).symm.trans ((congrArg j hxy).trans (fix y)))
  refine ⟨Q.det,?_,?_⟩
  · have nz := (LinearEquiv.ofInjectiveEndo Q.toLinearMap h).isUnit_det u u
    rw [LinearMap.det_toMatrix] at nz
    exact nz.ne_zero
  rw [volume_contraction,← fix,← map_smul]
  exact congrArg j (mul_cofactor u Q Y)

theorem volume_miss (pos : 0 < n) (zero : ∀ x, R (A x) = 0) :
    contract (simple (A ∘ u)) ((interior u Y).compContinuousLinearMap R) = 0 := by
  apply form_sep
  intro ξ
  rw [contract_eq,simple_apply,wedge_apply,map_zero]
  apply Finset.sum_eq_zero
  intro j _
  have eq : ((interior u Y).compContinuousLinearMap R) (j.removeNth (A ∘ u)) = 0 :=
    (interior u Y).map_coord_zero (m := R ∘ j.removeNth (A ∘ u)) ⟨0,pos⟩ (zero _)
  rw [eq,mul_zero,smul_zero]

end QINilpotent.PaperII.Assignment
