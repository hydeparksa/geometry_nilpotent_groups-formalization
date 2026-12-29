module

public import QINilpotent.PaperII.Forms.Divergence

/-! The vector paired with a covector by exterior multiplication.
Its projection to the first stratum is the vector b in red:closed. -/
@[expose] public section
namespace QINilpotent.PaperII.Forms
open Module Filter Topology Weak
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {n : ℕ}

theorem wedge_add (ξ ζ : L →L[ℝ] ℝ) (α : Form L n) :
    wedge (ξ+ζ) α = wedge ξ α + wedge ζ α := by
  have eq : (ξ+ζ).smulRight α = ξ.smulRight α + ζ.smulRight α := by
    ext v
    simp [add_smul]
  simp only [wedge,alt,eq,ContinuousAlternatingMap.alternatizeUncurryFin_add]

theorem wedge_zero (α : Form L n) : wedge (0 : L →L[ℝ] ℝ) α = 0 := by
  simpa only [zero_smul] using wedge_smul 0 (0 : L →L[ℝ] ℝ) α

variable [FiniteDimensional ℝ L]

noncomputable def push (A : L →L[ℝ] L) (C : Chain L n) : Chain L n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun α : Form L n => C (α.compContinuousLinearMap A)
    map_add' := fun α β => map_add C (α.compContinuousLinearMap A) (β.compContinuousLinearMap A)
    map_smul' := fun t α => map_smul C t (α.compContinuousLinearMap A) }

theorem push_apply (A : L →L[ℝ] L) (C : Chain L n) (α : Form L n) :
    push A C α = C (α.compContinuousLinearMap A) := rfl

noncomputable def pairing (C : Chain L (n+1)) (α : Form L n) : Dual ℝ (Dual ℝ L) where
  toFun := fun ξ => C (wedge ξ.toContinuousLinearMap α)
  map_add' := by intros; rw [map_add,wedge_add,map_add]
  map_smul' := by intros; rw [map_smul,wedge_smul,map_smul]; rfl

noncomputable def contract (C : Chain L (n+1)) (α : Form L n) : L :=
  (Module.evalEquiv ℝ L).symm (pairing C α)

theorem contract_eq (C : Chain L (n+1)) (α : Form L n) (ξ : L →L[ℝ] ℝ) :
    ξ (contract C α) = C (wedge ξ α) :=
  LinearMap.congr_fun ((Module.evalEquiv ℝ L).apply_symm_apply (pairing C α)) ξ.toLinearMap

theorem form_sep {v w : L} (h : ∀ ξ : L →L[ℝ] ℝ, ξ v = ξ w) : v = w :=
  (Module.evalEquiv ℝ L).injective (LinearMap.ext fun ξ => h ξ.toContinuousLinearMap)

theorem smooth_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → L}
    (h : ∀ ξ : L →L[ℝ] ℝ, ContDiff ℝ ∞ (fun x => ξ (u x))) : ContDiff ℝ ∞ u := by
  let b := Module.finBasis ℝ L
  have eq : u = fun x => ∑ j, b.coord j (u x) • b j := funext fun x => (b.sum_repr (u x)).symm
  rw [eq]
  exact ContDiff.sum fun j _ => (h (b.coord j).toContinuousLinearMap).smul contDiff_const

theorem smooth_target (C : Chain L (n+1)) (α : Form L n) :
    ContDiff ℝ ∞ (fun A : L →L[ℝ] L => contract (push A C) α) := by
  apply smooth_vector
  intro ξ
  simp only [contract_eq,push_apply]
  exact C.contDiff.comp (smooth_pull (contDiff_const (c := wedge ξ α)) contDiff_id)

theorem smooth_source (C : Chain L (n+1)) (α : Form L n) :
    ContDiff ℝ ∞ (fun A : L →L[ℝ] L => contract C (α.compContinuousLinearMap A)) := by
  apply smooth_vector
  intro ξ
  simp only [contract_eq]
  let T := (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ L ℝ (n := n)).comp
    (StrongDual.smulRightL ℝ L (Form L n) ξ)
  exact (C.comp T).contDiff.comp (smooth_pull (contDiff_const (c := α)) contDiff_id)

end QINilpotent.PaperII.Forms
