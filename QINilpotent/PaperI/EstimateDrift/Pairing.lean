module

public import QINilpotent.PaperI.EstimateDrift.Row

/-! Once the weak equation is supplied at each fixed test, its realisation
is precisely the conjugated row. No L² multiplier by the drift is needed. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

namespace Heat
open Operator Scaling Geometry.Free
namespace Drift
variable {V ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype κ] {c : ℕ} (R : Geometry.Free.Drift V ι κ)
    (F : Geometry.Free.Model V c)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {z : Ω → κ → ℝ}
    {u r : Family F.e μ} {W : Raw F.L Ω} (T : Letters ι) (ty : T.clock = some R.y)

noncomputable def commutator (u : Family F.e μ) (k : κ) : Family F.e μ :=
  D F.H.central.smooth (F.i (R.b (R.i k))) (D F.H.central.smooth (F.i (R.b (R.j k))) u) -
    D F.H.central.smooth (F.i (R.b (R.j k))) (D F.H.central.smooth (F.i (R.b (R.i k))) u)

/-- An equality of weak pairings on the original list, with the
scale-independent drift coefficients outside the commutators. -/
def Equation (z : Ω → κ → ℝ) (u r : Family F.e μ) : Prop :=
  ∀ n φ, ∀ᵐ ω ∂μ, r n φ ω =
    (D F.H.central.smooth (F.i (R.b R.y)) u n φ ω -
      ∑ k, z ω k * commutator R F u k n φ ω) +
        laplaceField F.H.central.smooth (F.i ∘ R.b) u T.space n φ ω

omit [Fintype κ] in
theorem commutator_pair (hu : Realised u W) (n : ℕ) (φ : Kernel F.e) (k : κ) :
    ∀ᵐ ω ∂μ, commutator R F u k n φ ω =
      -W n ω (leftS F.H.central (pair R F k) (asSchwartz φ)) := by
  have eq : commutator R F u k = D F.H.central.smooth (pair R F k) u :=
    (D_bracket F.H _ _).symm
  rw [eq,D_apply F.H.central.smooth,leftS_test]
  filter_upwards [Lp.coeFn_neg (u n (testField F.H.central.smooth univ (pair R F k) φ)),
    hu n (testField F.H.central.smooth univ (pair R F k) φ)] with ω he hω
  rw [he,Pi.neg_apply,hω]

include ty

theorem equation_realised (hu : Realised u W) (h : Equation R F T z u r) :
    Realised r (applied F.H.central (fun ω => twisted R F (z ω)) (adj T.heat) W) := by
  intro n φ
  have ht := T.heat_realised F.H (X := F.i ∘ R.b) hu n φ
  rw [ty] at ht
  dsimp only [clockField] at ht
  filter_upwards [h n φ,ht,ae_all_iff.mpr (commutator_pair R F hu n φ),
    Lp.coeFn_add (D F.H.central.smooth (F.i (R.b R.y)) u n φ)
      (laplaceField F.H.central.smooth (F.i ∘ R.b) u T.space n φ)] with ω he hω hc hsum
  simp only [Pi.add_apply,LinearMap.add_apply,Function.comp_apply,applied,
    ContinuousLinearMap.comp_apply] at hω
  rw [hsum,Pi.add_apply] at hω
  simp only [applied,ContinuousLinearMap.comp_apply,he,hc,mul_neg,Finset.sum_neg_distrib,
    sub_neg_eq_add,raw_row R F (z ω) T ty,← hω]
  ring

theorem power_pair (hu : Realised u W) (z : Ω → κ → ℝ) (j : T.Other) (k : ℕ) :
    Realised ((D F.H.central.smooth (F.i (R.b j.val))^k) u)
      (applied F.H.central (fun ω => twisted R F (z ω))
        (adj ((FreeAlgebra.ι ℝ j.val)^k)) W) := by
  have neq : j.val ≠ R.y := fun eq => j.property.2 (eq.symm ▸ ty)
  intro n φ
  have h := power_realised F.H (X := F.i ∘ R.b) hu j.val k n φ
  simpa only [applied,adj_pow,adj_letter,map_pow,map_neg,onS_letter,Function.comp_apply,
    fixed R F _ neq] using h

end Drift
end Heat

end QINilpotent.PaperI.Estimates
