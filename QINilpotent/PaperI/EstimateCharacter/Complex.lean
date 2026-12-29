module

public import QINilpotent.PaperI.EstimateGrading.Identities

/-! Real pairings suffice for the estimates. To apply the character test,
record a pair of real vectors by the map taking z to the real part of
z times the corresponding complex vector. This model of complexification
keeps transposition and the real estimates unchanged. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module


def ComplexPair (M : Type*) [AddCommGroup M] [Module ℝ M] := ℂ →ₗ[ℝ] M

namespace ComplexPair

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

noncomputable instance additive : AddCommGroup (ComplexPair M) :=
  inferInstanceAs (AddCommGroup (ℂ →ₗ[ℝ] M))

noncomputable instance real : Module ℝ (ComplexPair M) :=
  inferInstanceAs (Module ℝ (ℂ →ₗ[ℝ] M))

def part (f : ComplexPair M) : ℂ →ₗ[ℝ] M := f

theorem ext {f g : ComplexPair M} (h : ∀ z, f.part z = g.part z) : f = g :=
  LinearMap.ext h

theorem part_add (f g : ComplexPair M) (z : ℂ) :
    (f+g).part z = f.part z + g.part z := rfl

theorem part_sub (f g : ComplexPair M) (z : ℂ) :
    (f-g).part z = f.part z - g.part z := rfl

theorem part_real (f : ComplexPair M) (r : ℝ) (z : ℂ) :
    (r • f).part z = r • f.part z := rfl

theorem part_zero (z : ℂ) : (0 : ComplexPair M).part z = 0 := rfl

noncomputable def scale (c : ℂ) (f : ComplexPair M) : ComplexPair M :=
  f.part.comp (LinearMap.mulRight ℝ c)

noncomputable instance complex : Module ℂ (ComplexPair M) where
  smul := scale
  mul_smul r s f := ext fun z => congrArg f.part (mul_assoc z r s).symm
  one_smul f := ext fun z => congrArg f.part (mul_one z)
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul r s f := ext fun z => (congrArg f.part (mul_add z r s)).trans (map_add _ _ _)
  zero_smul f := ext fun z => (congrArg f.part (mul_zero z)).trans (map_zero _)

theorem part_smul (c : ℂ) (f : ComplexPair M) (z : ℂ) :
    (c • f).part z = f.part (z*c) := rfl

instance tower : IsScalarTower ℝ ℂ (ComplexPair M) where
  smul_assoc r c f := by
    apply ext
    intro z
    rw [part_real,part_smul,part_smul,mul_smul_comm,map_smul]

/-- View a real vector as a complex vector. -/
noncomputable def ofReal : M →ₗ[ℝ] ComplexPair M where
  toFun x := Complex.reLm.smulRight x
  map_add' x y := ext fun z => smul_add z.re x y
  map_smul' r x := ext fun z => smul_comm z.re r x

theorem ofReal_part (x : M) (z : ℂ) : (ofReal x).part z = z.re • x := rfl

theorem ofReal_one (x : M) : (ofReal x).part 1 = x := by
  rw [ofReal_part,Complex.one_re,one_smul]

theorem ofReal_injective : Function.Injective (ofReal (M := M)) := by
  intro x y he
  rw [← ofReal_one x,he,ofReal_one]

/-- The extension of a real action to complex coefficients. -/
noncomputable def extend (T : End ℝ M) : End ℂ (ComplexPair M) where
  toFun f := T.comp f.part
  map_add' f g := ext fun z => T.map_add (f.part z) (g.part z)
  map_smul' _ _ := rfl

theorem extend_part (T : End ℝ M) (f : ComplexPair M) (z : ℂ) :
    (extend T f).part z = T (f.part z) := rfl

theorem extend_real (T : End ℝ M) (x : M) :
    extend T (ofReal x) = ofReal (T x) :=
  ext fun z => T.map_smul z.re x

theorem extend_zero : extend (0 : End ℝ M) = 0 := rfl

theorem extend_mul (S T : End ℝ M) : extend (S*T) = extend S * extend T := rfl

theorem extend_sub (S T : End ℝ M) : extend (S-T) = extend S - extend T := rfl

end ComplexPair

end QINilpotent.PaperI.Estimates
