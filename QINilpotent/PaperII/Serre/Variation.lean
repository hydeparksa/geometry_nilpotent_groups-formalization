module

public import QINilpotent.PaperII.Serre.Jet

/-! A first-order variation of the generators descends as soon as the Serre relations vanish in the variation algebra. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {A : Datum ι}
    {u v w : Positive K A} {D : LieDerivation K (Positive K A) (Positive K A)}

structure Variation (K : Type*) [Field K] (A : Datum ι)
    (D : LieDerivation K (Positive K A) (Positive K A)) where
  hom : Positive K A →ₗ⁅K⁆ Jet D
  first : ∀ i, (hom (gen K A i)).base = gen K A i

namespace Variation
variable (f : Variation K A D)

theorem base (u : Positive K A) : (f.hom u).base = u := by
  have t : (Jet.forget D).comp f.hom = LieHom.id := hom_ext f.first
  exact DFunLike.congr_fun t u

noncomputable def value : Module.End K (Positive K A) :=
  (Jet.velocity D).comp f.hom.toLinearMap

noncomputable def coeff : Positive K A →ₗ[K] K :=
  (Jet.coefficient D).comp f.hom.toLinearMap

theorem rule (u v : Positive K A) :
    f.value ⁅u,v⁆ = ⁅u,f.value v⁆ + ⁅f.value u,v⁆ +
      f.coeff u • D v - f.coeff v • D u := by
  change (f.hom ⁅u,v⁆).tangent = _
  rw [f.hom.map_lie,Jet.lie]
  dsimp only
  rw [f.base,f.base]
  rfl

theorem coeff_lie (u v : Positive K A) : f.coeff ⁅u,v⁆ = 0 := by
  change (f.hom ⁅u,v⁆).scalar = _
  rw [f.hom.map_lie]
  rfl

end Variation

end QINilpotent.PaperII.Serre
