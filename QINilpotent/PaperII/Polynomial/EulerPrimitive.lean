module

public import QINilpotent.PaperII.Polynomial.Order

/-! Division of an ordinary polynomial by the Euler operator shifted
by a positive scalar, without a choice of homogeneous components. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {n : ℕ} {p q : L → ℂ}

noncomputable def radial (p : L → ℂ) (x : L) := direction x p x

omit [FiniteDimensional ℝ L] in
theorem radial_const (c : ℂ) (x : L) : radial (fun _ => c) x = 0 := by
  rw [radial,direction_const]

omit [FiniteDimensional ℝ L] in
theorem radial_add (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (x : L) :
    radial (fun z => p z + q z) x = radial p x + radial q x :=
  congrArg (fun T : L →L[ℝ] ℂ => T x)
    (((hp.differentiable (by simp) x).hasFDerivAt.add (hq.differentiable (by simp) x).hasFDerivAt).fderiv)

theorem Poly.primitive (hp : Poly n p) (r : ℝ) (hr : 0 < r) :
    ∃ q, Poly n q ∧ ∀ x, radial q x + r • q x = p x := by
  induction hp generalizing r with
  | zero => exact ⟨_,.zero _,fun x => by rw [radial_const,smul_zero,add_zero]⟩
  | const n c =>
    exact ⟨_,.const n (r⁻¹ • c),fun x => by rw [radial_const,zero_add,smul_inv_smul₀ hr.ne']⟩
  | add _ _ h k =>
    obtain ⟨u,hu,eu⟩ := h r hr
    obtain ⟨v,hv,ev⟩ := k r hr
    refine ⟨_,hu.add hv,fun x => ?_⟩
    rw [radial_add hu.smooth hv.smooth,smul_add,add_add_add_comm,eu,ev]
  | mul l _ h =>
    obtain ⟨u,hu,eu⟩ := h (1+r) (by positivity)
    refine ⟨_,hu.mul l,fun x => ?_⟩
    dsimp only
    rw [← eu x,radial,direction_mul l hu.smooth,radial,add_smul,one_smul,
      smul_comm r (l x),smul_add,smul_add,add_assoc]

theorem Poly.radial_primitive (hp : Poly n p) (l : L →ₗ[ℝ] ℝ) :
    ∃ q, Poly (n+1) q ∧ ∀ x, radial q x = l x • p x := by
  obtain ⟨u,hu,eu⟩ := hp.primitive 1 zero_lt_one
  refine ⟨_,hu.mul l,fun x => ?_⟩
  rw [← eu x,radial,direction_mul l hu.smooth,radial,one_smul,smul_add]

end QINilpotent.PaperII.Weak
