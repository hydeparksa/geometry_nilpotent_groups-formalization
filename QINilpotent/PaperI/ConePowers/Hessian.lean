module

public import QINilpotent.PaperI.ConePowers.Commutators

/-! Reading the ordered horizontal Hessian and its alternating part by a real functional. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII PaperII.FiniteType

variable {M ι κ V Z : Type*} [AddCommGroup M] [Module ℂ M]
    [Module ℝ M]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {F : Components V Z M} {X : V → End ℂ M} {t : Triple V Z} {d : ℕ}

noncomputable def sample (F : Components V Z M) (l : Dual ℝ M) : V :=
  (evalEquiv ℝ V).symm (l.comp F.u)

omit [Module ℂ M] [FiniteDimensional ℝ Z] in
theorem sample_apply (F : Components V Z M) (l : Dual ℝ M) (p : Dual ℝ V) :
    p (sample F l) = l (F.u p) := apply_evalEquiv_symm_apply ℝ V p (l.comp F.u)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z] in
theorem hessian (sys : F.solves t X) (x y : V) (p : Dual ℝ Z) :
    X x (X y (F.z p)) = F.u (p.comp (t.T y x)) := by
  rw [eq_neg_of_add_eq_zero_left (sys.2 y p),map_neg,
    eq_neg_of_add_eq_zero_left (sys.1 y x p),neg_neg]

omit [FiniteDimensional ℝ Z] in
theorem commutator (sys : F.solves t X) (l : Dual ℝ M) (x y : V) (p : Dual ℝ Z) :
    l (X x (X y (F.z p)) - X y (X x (F.z p))) = p (t.T (sample F l) x y) := by
  rw [hessian sys,hessian sys,map_sub,← sample_apply,← sample_apply,
    LinearMap.comp_apply,LinearMap.comp_apply,← map_sub]
  have cyclic := t.cyclic (sample F l) x y
  rw [t.skew y _ x,← sub_eq_add_neg,sub_eq_zero] at cyclic
  exact congrArg p (sub_eq_iff_eq_add.mpr cyclic.symm)

theorem read_squares (sys : F.solves t X) (v : ι → V) (b : Basis κ ℝ (Dual ℝ Z))
    (h : ∀ l, (∀ i j, t.T (sample F l) (v i) (v j) = 0) →
      ∀ i, t.T (v i) (v i) (sample F l) = 0) :
    ReadsSquares (fun i => X (v i)) (fun k => F.z (b k)) := by
  intro l q i k
  have a (j m : ι) : t.T (sample F l) (v j) (v m) = 0 := by
    apply (evalEquiv ℝ Z).injective
    refine b.ext fun p => ?_
    change b p (t.T (sample F l) (v j) (v m)) = b p 0
    rw [← commutator sys,map_zero]
    exact q j m p
  rw [hessian sys,← sample_apply,LinearMap.comp_apply,h l a,map_zero]

end QINilpotent.PaperI.Cones
