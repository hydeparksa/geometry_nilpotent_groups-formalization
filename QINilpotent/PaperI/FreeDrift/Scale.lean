module

public import QINilpotent.PaperI.FreeDrift.Action

/-! A diagonal substitution commutes with the drift as soon as the
multiplier of each bracket is that of the distinguished letter. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module PaperII
open scoped ContDiff

namespace Drift
variable {V ι T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype T] {c : ℕ} (D : Drift V ι T) (F : Model V c) (z : T → ℝ)
variable (A : F.L →L[ℝ] F.L)
    (br : ∀ x y, A (F.e.ad x y) = F.e.ad (A x) (A y))
    (r : ι → ℝ) (eig : ∀ k, A (F.i (D.b k)) = r k • F.i (D.b k))
    (weights : ∀ t, r D.y = r (D.i t) * r (D.j t))

include br eig weights in
theorem scale_correction : A (D.correction F z) = r D.y • D.correction F z := by
  rw [D.correction_apply,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul,br,eig,eig,map_smul F.e.ad,smul_apply,map_smul,
    ← mul_smul (r (D.i t)),← weights,smul_comm]

include br eig weights in
theorem linear_commute (x : F.L) : A (D.linear F z x) = D.linear F z (A x) := by
  let L := (A.comp (D.linear F z)).toLinearMap
  let R := ((D.linear F z).comp A).toLinearMap
  have gen : L.comp F.i = R.comp F.i := by
    refine D.b.ext fun k => ?_
    change A (D.linear F z (F.i (D.b k))) = D.linear F z (A (F.i (D.b k)))
    by_cases h : k = D.y
    · subst k
      rw [D.linear_y,map_add,D.scale_correction F z A br r eig weights,eig,
        map_smul,D.linear_y,smul_add]
    · rw [D.linear_fixed F z h,eig,map_smul,D.linear_fixed F z h]
  have first (v : V) : L (F.i v) = R (F.i v) := LinearMap.congr_fun gen v
  have full : (L-R).ker = ⊤ := by
    refine F.H.eq_top (fun v => sub_eq_zero.mpr (first v)) ?_
    intro v y hy
    have eq : L y = R y := sub_eq_zero.mp hy
    apply sub_eq_zero.mpr
    change A (D.linear F z (F.e.ad (F.i v) y)) = D.linear F z (A (F.e.ad (F.i v) y))
    rw [D.linear_ad,br,br,D.linear_ad]
    exact congrArg₂ (fun a b => F.e.ad a b) (first v) eq
  exact sub_eq_zero.mp (show x ∈ (L-R).ker by rw [full]; exact Submodule.mem_top)

theorem commute (f : F.G →* F.G) (hf : Continuous f) (r : ι → ℝ)
    (eig : ∀ k, f (F.H.horizontal.lift (D.b k)) = F.H.horizontal.lift (r k • D.b k))
    (weights : ∀ t, r D.y = r (D.i t) * r (D.j t)) (x : F.G) :
    f (D.act F z x) = D.act F z (f x) := by
  let P := F.e.logHom F.e f hf
  have he (k : ι) : P (F.i (D.b k)) = r k • F.i (D.b k) := by
    apply F.e.exp.injective
    rw [← map_smul F.i]
    exact (F.e.exp_logHom _ _ _ _).trans (eig k)
  obtain ⟨y,rfl⟩ := F.e.exp.surjective x
  rw [D.act_exp,← F.e.exp_logHom F.e f hf,← F.e.exp_logHom F.e f hf y,D.act_exp]
  exact congrArg F.e.exp (D.linear_commute F z P
    (ExpChart.logHom_ad F.H.smooth F.H.smooth f hf) r he weights y)

end Drift

end QINilpotent.PaperI.Geometry.Free
