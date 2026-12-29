module

public import QINilpotent.PaperII.Cartan.Integration
public import QINilpotent.PaperII.Forms.Weight

/-! The tests of red:ce, extended to all endomorphisms by
ordinary pullback. Equal weights make the extension invariant under
conjugation by a dilation. Differentiate that same identity to carry
rank-one variations to normalised coordinates. -/
@[expose] public section
namespace QINilpotent.PaperII.Cartan
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree Forms Weak ContinuousAlternatingMap
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    {n : ℕ}
    {P Q : (L →L[ℝ] L) → ℝ} {r : ℝ}
    {A B M N : L →L[ℝ] L}

inductive HomologyTest (e : ExpChart G L) (D : Dilations G) :
    ((L →L[ℝ] L) → ℝ) → Prop
  | const (a : ℝ) : HomologyTest e D (fun _ => a)
  | coeff {n q : ℕ} {C : Chain L (n+1)} {α : Form L (n+1)}
      (hC : Cycle e C) (ha : Closed e α) (wC : chainWeight e D q C)
      (wa : formWeight e D q α) : HomologyTest e D (minor C α)
  | add {P Q : (L →L[ℝ] L) → ℝ} : HomologyTest e D P → HomologyTest e D Q → HomologyTest e D (P + Q)
  | smul (a : ℝ) {P : (L →L[ℝ] L) → ℝ} : HomologyTest e D P → HomologyTest e D (a • P)

variable (hp : HomologyTest e D P)

omit [IsTopologicalGroup G] in
theorem HomologyTest.scale (hp : HomologyTest e D P) (hr : 0 < r)
    (h : ∀ v, D.linear e r (B v) = A (D.linear e r v)) : P A = P B := by
  induction hp with
  | const => rfl
  | @coeff n q C α _ _ wc wa =>
    have eq := wc r hr (α.compContinuousLinearMap A)
    rw [wa.scale hr h,map_smul] at eq
    exact mul_left_cancel₀ (pow_ne_zero q hr.ne') eq.symm
  | add _ _ u v => exact congrArg₂ (· + ·) u v
  | smul a _ u => exact congrArg (a • ·) u

variable [FiniteDimensional ℝ L]
include hp

omit [IsTopologicalGroup G] in
theorem HomologyTest.smooth : ContDiff ℝ ∞ P := by
  induction hp with
  | const => exact contDiff_const
  | coeff => exact minor_smooth _ _
  | add _ _ u v => exact u.add v
  | smul _ _ u => exact contDiff_const.smul u

omit [IsTopologicalGroup G] in
theorem HomologyTest.derivative (hr : 0 < r)
    (h : ∀ v, D.linear e r (B v) = A (D.linear e r v))
    (k : ∀ v, D.linear e r (N v) = M (D.linear e r v)) :
    fderiv ℝ P A M = fderiv ℝ P B N := by
  have eq (s : ℝ) : P (A + s • M) = P (B + s • N) :=
    hp.scale hr (fun v => by simp [h,k])
  have d (U W : L →L[ℝ] L) : HasDerivAt (fun s : ℝ => P (U + s • W)) (fderiv ℝ P U W) 0 := by
    have a := (hp.smooth.differentiable (by simp) (U + (0 : ℝ) • W)).hasFDerivAt.comp_hasDerivAt 0
      (((hasDerivAt_id' (0 : ℝ)).smul_const W).const_add U)
    simpa only [one_smul,zero_smul,add_zero] using! a
  exact ((funext eq) ▸ d A M : HasDerivAt (fun s : ℝ => P (B + s • N)) _ _).unique (d B N)

omit [IsTopologicalGroup G] in
theorem HomologyTest.rank_one (hr : 0 < r)
    (h : ∀ v, D.linear e r (B v) = A (D.linear e r v)) (ξ : L →L[ℝ] ℝ) (u : L) :
    fderiv ℝ P A (ξ.smulRight (D.linear e r u)) =
      fderiv ℝ P B ((ξ.comp (D.linear e r)).smulRight u) :=
  hp.derivative hr h (fun v => by simp)

end QINilpotent.PaperII.Cartan
