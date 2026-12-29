module

public import QINilpotent.PaperI.ScaleWord.Basis

/-! The full derivative includes the scale parameter. Centring eliminates the off-diagonal term. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology PaperII
open scoped ContDiff Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable [FiniteDimensional ℝ L]

def liftWord (f : ℝ × L → L) (p : ℝ × L) := (p.1, f p)

variable {P} {f : ℝ × L → L}

theorem Word.lift_smooth (h : P.Word f) : ContDiff ℝ ∞ (liftWord f) :=
  contDiff_fst.prodMk h.poly.smooth

theorem Word.lift_regular (h : P.Word f) (z : Centred f) (d : Tangent f id) :
    HasStrictFDerivAt (liftWord f) (ContinuousLinearEquiv.refl ℝ (ℝ × L) : _ →L[ℝ] _) 0 := by
  let A := fderiv ℝ (liftWord f) 0
  have der : HasFDerivAt (liftWord f) A 0 :=
    (h.lift_smooth.differentiable (by simp) _).hasFDerivAt
  have along (v : ℝ × L) : HasDerivAt (fun s : ℝ => liftWord f (s • v)) (A v) 0 := by
    have dd : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
    exact (show HasFDerivAt (liftWord f) A ((0 : ℝ) • v) by rw [zero_smul]; exact der).comp_hasDerivAt 0 dd
  have t (r : ℝ) : A (r,0) = (r,0) := by
    have hh := along (r,0)
    simp only [liftWord,Prod.smul_mk,smul_zero,z _] at hh
    exact hh.unique (by simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const r).prodMk (hasDerivAt_const _ (0 : L)))
  have l (x : L) : A (0,x) = (0,x) := by
    have hh := along (0,x)
    simp only [liftWord,Prod.smul_mk,smul_zero] at hh
    exact hh.unique ((hasDerivAt_const _ (0 : ℝ)).prodMk (d x))
  have eq : A = (ContinuousLinearEquiv.refl ℝ (ℝ × L) : _ →L[ℝ] _) := by
    apply ContinuousLinearMap.ext
    rintro ⟨r,x⟩
    rw [show (r,x) = (r,0) + (0,x) by simp,map_add,t,l]
    rfl
  rw [← eq]
  exact h.lift_smooth.contDiffAt.hasStrictFDerivAt der (by simp)

end Split

end QINilpotent.PaperI.Scaling
