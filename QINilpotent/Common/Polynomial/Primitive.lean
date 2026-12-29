module

public import QINilpotent.Common.Polynomial.Regularity
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Polynomial primitives in one variable with polynomial dependence
on auxiliary parameters. The exponent in the induction absorbs the
time component of a linear form. -/
@[expose] public section
namespace QINilpotent
open Module
open scoped ContDiff

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × ℝ → F}

theorem PolynomialMap.weighted_primitive (h : PolynomialMap f) (n : ℕ) :
    ∃ g : E × ℝ → F, PolynomialMap g ∧ (∀ x, g (x,0) = 0) ∧
      ∀ x t, HasDerivAt (fun s => g (x,s)) (t ^ n • f (x,t)) t := by
  induction h generalizing n with
  | const v =>
    let k : ℝ := ((n + 1 : ℕ) : ℝ)
    have a : k ≠ 0 := by unfold k; positivity
    have d : PolynomialMap (fun p : E × ℝ => p.2) := by
      simpa using (PolynomialMap.factor (LinearMap.snd ℝ E ℝ) (.const (1 : ℝ)))
    refine ⟨fun p => k⁻¹ • (p.2 ^ (n + 1) • v),(PolynomialMap.const _).smul ((d.pow _).smul (.const _)),
      by simp,fun x t => ?_⟩
    have u := (((hasDerivAt_id' t).fun_pow (n+1)).smul_const v).const_smul k⁻¹
    rw [Nat.add_sub_cancel,mul_one,← mul_smul,← mul_assoc,inv_mul_cancel₀ a,one_mul] at u
    exact u
  | add _ _ p q =>
    obtain ⟨u,hu,zu,du⟩ := p n
    obtain ⟨v,hv,zv,dv⟩ := q n
    refine ⟨_,hu.add hv,by simp [zu,zv],fun x t => ?_⟩
    rw [smul_add]
    exact (du x t).fun_add (dv x t)
  | @factor l f _ p =>
    obtain ⟨u,hu,zu,du⟩ := p n
    obtain ⟨v,hv,zv,dv⟩ := p (n+1)
    let L := (l.comp (LinearMap.inl ℝ E ℝ)).comp (LinearMap.fst ℝ E ℝ)
    let a := l (0,1)
    refine ⟨_,(PolynomialMap.factor L hu).add ((PolynomialMap.const a).smul hv),by simp [zu,zv],fun x t => ?_⟩
    have e : l (x,t) = l (x,0) + t * a := by
      rw [show (x,t) = (x,0) + t • ((0,1) : E × ℝ) by simp,map_add,map_smul]
      rfl
    have m : t ^ n • l (x,t) • f (x,t) =
        l (x,0) • t ^ n • f (x,t) + a • t ^ (n+1) • f (x,t) := by
      rw [e,add_smul,smul_add,pow_succ]
      simp only [smul_smul]
      ring_nf
    rw [m]
    exact ((du x t).const_smul (l (x,0))).fun_add ((dv x t).const_smul a)

theorem PolynomialMap.primitive [FiniteDimensional ℝ E] (h : PolynomialMap f)
    {a : E → F} (b : PolynomialMap a) :
    ∃ g : E × ℝ → F, PolynomialMap g ∧ (∀ x, g (x,0) = a x) ∧
      ∀ x t, HasDerivAt (fun s => g (x,s)) (f (x,t)) t := by
  obtain ⟨g,p,o,d⟩ := h.weighted_primitive 0
  have v := b.comp (PolynomialMap.linear (LinearMap.fst ℝ E ℝ))
  refine ⟨_,v.add p,by simp [o],fun x t => ?_⟩
  simpa only [pow_zero,one_smul] using! (d x t).const_add (a x)

theorem PolynomialMap.pair {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] {u : E → A} {v : E → B}
    (h : PolynomialMap u) (k : PolynomialMap v) : PolynomialMap (fun x => (u x,v x)) := by
  simpa using (h.map (LinearMap.inl ℝ A B)).add (k.map (LinearMap.inr ℝ A B))

end QINilpotent
