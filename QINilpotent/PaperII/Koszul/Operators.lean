module

public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! The two Koszul operators on alternating maps with values in a real representation. -/
@[expose] public section
namespace QINilpotent.PaperII.Koszul
open Module
open scoped RealInnerProductSpace

variable {U W I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [AddCommGroup W] [Module ℝ W] [Fintype I] {n k : ℕ}
    {X R : U →ₗ[ℝ] Module.End ℝ W} {b : OrthonormalBasis I ℝ U}

abbrev Alt (U W : Type*) [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    (k : ℕ) := U [⋀^Fin k]→ₗ[ℝ] W

def value (v : Fin k → U) : Alt U W k →ₗ[ℝ] W where
  toFun f := f v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def down (b : OrthonormalBasis I ℝ U) (X : U →ₗ[ℝ] Module.End ℝ W)
    (k : ℕ) : Alt U W (k+1) →ₗ[ℝ] Alt U W k where
  toFun f := ∑ i, (X (b i)).compAlternatingMap (f.curryLeft (b i))
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact AlternatingMap.ext fun v => map_add (X (b i)) _ _
  map_smul' r f := by
    rw [RingHom.id_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact AlternatingMap.ext fun v => map_smul (X (b i)) r _

theorem down_apply (b : OrthonormalBasis I ℝ U) (X : U →ₗ[ℝ] Module.End ℝ W)
    (f : Alt U W (k+1)) (v : Fin k → U) :
    down b X k f v = ∑ i, X (b i) (f (Matrix.vecCons (b i) v)) :=
  map_sum (value v) (fun i => (X (b i)).compAlternatingMap (f.curryLeft (b i))) _

noncomputable def action (R : U →ₗ[ℝ] Module.End ℝ W) (f : Alt U W k) :
    U →ₗ[ℝ] Alt U W k where
  toFun u := (R u).compAlternatingMap f
  map_add' u v := by rw [map_add]; rfl
  map_smul' r u := by rw [map_smul,RingHom.id_apply]; rfl

noncomputable def up (R : U →ₗ[ℝ] Module.End ℝ W) (k : ℕ) :
    Alt U W k →ₗ[ℝ] Alt U W (k+1) where
  toFun f := AlternatingMap.alternatizeUncurryFin (action R f)
  map_add' f g := by
    have e : action R (f + g) = action R f + action R g :=
      LinearMap.ext fun u => AlternatingMap.ext fun v => map_add (R u) _ _
    rw [e,AlternatingMap.alternatizeUncurryFin_add]
  map_smul' r f := by
    have e : action R (r • f) = r • action R f :=
      LinearMap.ext fun u => AlternatingMap.ext fun v => map_smul (R u) _ _
    rw [e,AlternatingMap.alternatizeUncurryFin_smul,RingHom.id_apply]

theorem up_apply (R : U →ₗ[ℝ] Module.End ℝ W) (f : Alt U W k) (v : Fin (k+1) → U) :
    up R k f v = ∑ j : Fin (k+1), (-1:ℤ)^j.val • R (v j) (f (j.removeNth v)) :=
  AlternatingMap.alternatizeUncurryFin_apply (action R f) v

end QINilpotent.PaperII.Koszul
