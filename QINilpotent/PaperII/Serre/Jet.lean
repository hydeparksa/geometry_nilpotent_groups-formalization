module

public import QINilpotent.PaperII.Serre.Universal

/-! A Lie algebra for first-order variations of the generators. The scalar component records the coefficient of a formal derivation D. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}

@[ext] structure Jet (D : LieDerivation K L L) where
  base : L
  tangent : L
  scalar : K

namespace Jet
variable {D : LieDerivation K L L}

def triple : Jet D ≃ L × L × K where
  toFun x := ⟨x.base,x.tangent,x.scalar⟩
  invFun x := ⟨x.1,x.2.1,x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance group : AddCommGroup (Jet D) := triple.addCommGroup

instance module : Module K (Jet D) :=
  { triple with map_add' _ _ := rfl : Jet D ≃+ L × L × K }.module K

instance bracket : Bracket (Jet D) (Jet D) where
  bracket x y := ⟨⁅x.base,y.base⁆,⁅x.base,y.tangent⁆ + ⁅x.tangent,y.base⁆ +
    x.scalar • D y.base - y.scalar • D x.base,0⟩

theorem zero : (0 : Jet D) = ⟨0,0,0⟩ := rfl
theorem add (x y : Jet D) :
    x + y = ⟨x.base + y.base,x.tangent + y.tangent,x.scalar + y.scalar⟩ := rfl
theorem smul (t : K) (x : Jet D) : t • x = ⟨t • x.base,t • x.tangent,t • x.scalar⟩ := rfl
theorem lie (x y : Jet D) : ⁅x,y⁆ =
    ⟨⁅x.base,y.base⁆,⁅x.base,y.tangent⁆ + ⁅x.tangent,y.base⁆ +
      x.scalar • D y.base - y.scalar • D x.base,0⟩ := rfl

instance lieRing : LieRing (Jet D) where
  add_lie _ _ _ := by simp [lie,add,add_smul,smul_add]; abel
  lie_add _ _ _ := by simp [lie,add,add_smul,smul_add]; abel
  lie_self x := by simp [lie,zero]; rw [← lie_skew,neg_add_cancel]
  leibniz_lie x y z := by
    simp [lie,add,smul_sub]
    rw [← lie_skew z.base (D y.base),← lie_skew z.base (D x.base),smul_neg,smul_neg]
    abel

instance lieAlgebra : LieAlgebra K (Jet D) where
  lie_smul _ _ _ := by simp [lie,smul,smul_sub,smul_add,smul_smul,mul_comm]

end Jet

namespace Jet

variable (D : LieDerivation K L L)

def forget : Jet D →ₗ⁅K⁆ L where
  toFun := Jet.base
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

def velocity : Jet D →ₗ[K] L where
  toFun := Jet.tangent
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coefficient : Jet D →ₗ[K] K where
  toFun := Jet.scalar
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Jet

end QINilpotent.PaperII.Serre
