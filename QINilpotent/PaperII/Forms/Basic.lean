module

public import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-! Left forms and chains in finite dimensions. Chains are taken in
the dual of alternating forms. Evaluating on tuples of basis vectors
detects smoothness. -/
@[expose] public section
namespace QINilpotent.PaperII.Forms
open Module Filter Topology ContinuousAlternatingMap
open scoped ContDiff

abbrev Form (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] (n : ℕ) :=
  L [⋀^Fin n]→L[ℝ] ℝ

abbrev Chain (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] (n : ℕ) :=
  Form L n →L[ℝ] ℝ

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {n : ℕ}

noncomputable def simple (v : Fin n → L) : Chain L n :=
  ContinuousAlternatingMap.apply ℝ L ℝ v

theorem simple_apply (v : Fin n → L) (α : Form L n) : simple v α = α v := rfl

variable {ι : Type*} (b : Basis ι ℝ L)

noncomputable def coordinates (n : ℕ) : Form L n →ₗ[ℝ] ((Fin n → ι) → ℝ) :=
  LinearMap.pi fun j => (simple (b ∘ j)).toLinearMap

theorem coordinates_injective (n : ℕ) : Function.Injective (coordinates b n) := by
  intro α β h
  exact toAlternatingMap_injective (b.ext_alternating fun j _ => congrFun h j)

variable [FiniteDimensional ℝ L]

instance finiteForm (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] (n : ℕ) : FiniteDimensional ℝ (Form L n) :=
  FiniteDimensional.of_injective _ (coordinates_injective (Module.finBasis ℝ L) n)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_of_eval {u : E → Form L n}
    (h : ∀ v, ContDiff ℝ ∞ (fun x => u x v)) : ContDiff ℝ ∞ u := by
  let b := Module.finBasis ℝ L
  let C := coordinates b n
  obtain ⟨R,hr⟩ := C.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (coordinates_injective b n))
  have a : ContDiff ℝ ∞ (C ∘ u) := contDiff_pi.mpr fun j => h (b ∘ j)
  have eq : u = R.toContinuousLinearMap ∘ (C ∘ u) :=
    funext fun x => (LinearMap.congr_fun hr (u x)).symm
  exact eq.symm ▸ R.toContinuousLinearMap.contDiff.comp a

theorem smooth_eval {u : E → Form L n} (hu : ContDiff ℝ ∞ u)
    {v : E → Fin n → L} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x => u x (v x)) := by
  let a := Module.finBasis ℝ (Form L n)
  have eq (x : E) : u x (v x) = ∑ j, a.coord j (u x) • a j (v x) := by
    have d := congrArg (simple (v x)) (a.sum_repr (u x))
    rw [_root_.map_sum] at d
    simp only [_root_.map_smul,simple_apply] at d
    exact d.symm
  simp_rw [eq]
  apply ContDiff.sum
  intro j _
  exact ((a.coord j).toContinuousLinearMap.contDiff.comp hu).smul
    ((a j).toContinuousMultilinearMap.contDiff.comp hv)

theorem smooth_pull {u : E → Form L n} (hu : ContDiff ℝ ∞ u)
    {A : E → L →L[ℝ] L} (ha : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (fun x => (u x).compContinuousLinearMap (A x)) := by
  apply smooth_of_eval
  intro v
  exact smooth_eval hu (v := fun x j => A x (v j))
    (contDiff_pi.mpr fun _ => ha.clm_apply contDiff_const)

end QINilpotent.PaperII.Forms
