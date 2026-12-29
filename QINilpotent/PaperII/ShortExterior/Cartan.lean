module

public import QINilpotent.PaperII.ShortExterior.Bracket

/-! The Chevalley–Eilenberg differential of the raising operators and the Cartan formula for insertion. -/
@[expose] public section
namespace QINilpotent.PaperII.Short.Exterior
open Module Koszul
open scoped RealInnerProductSpace
variable {U W I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [AddCommGroup W] [Module ℝ W] [Fintype I] {n k : ℕ}
    {X R : U →ₗ[ℝ] Module.End ℝ W} {b : OrthonormalBasis I ℝ U}
    {C : U →ₗ[ℝ] Module.End ℝ U} {A B : Module.End ℝ U}


noncomputable def d (R : U →ₗ[ℝ] Module.End ℝ W) (C : U →ₗ[ℝ] Module.End ℝ U) (k : ℕ) :
    Alt U W k →ₗ[ℝ] Alt U W (k+1) := alt.comp (symbol R C (1/2))

theorem d_zero (f : Alt U W 0) : d R C 0 f = up R 0 f := by
  have t : symbol R C (1/2) f = action R f := by
    ext x v
    rw [symbol_apply,Finset.univ_eq_empty,Finset.sum_empty,smul_zero,add_zero]
    rfl
  rw [d,LinearMap.comp_apply,t]
  rfl

theorem insert_zero (x : U) (f : Alt U W 0) :
    insert x (d R C 0 f) = motion R C x f := by
  ext v
  rw [insert_apply,d_zero,up_cons,motion_apply,Finset.univ_eq_empty,Finset.sum_empty,
    Finset.sum_empty,add_zero,sub_zero]

theorem insert_symbol_map (a : Compatible R C) (x : U) (f : Alt U W (k+1)) :
    (insert x).comp (symbol R C (1/2) f) =
      symbol R C (1/2) (insert x f) - (1/2:ℝ) • f.curryLeft.comp (C x) := by
  apply LinearMap.ext
  intro y
  rw [LinearMap.comp_apply,insert_symbol,a.skew,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.comp_apply]
  change _ + (1/2:ℝ) • f.curryLeft (-C x y) = _
  rw [map_neg,smul_neg,sub_eq_add_neg]

theorem insert_d (a : Compatible R C) (x : U) (f : Alt U W (k+1)) :
    insert x (d R C (k+1) f) = motion R C x f - d R C k (insert x f) := by
  have z : alt (f.curryLeft.comp (C x)) = slots (C x) f := rfl
  have e : motion R C x f = symbol R C (1/2) f x + (1/2:ℝ) • slots (C x) f := by
    ext v
    rw [motion_apply,add_apply,symbol_apply,smul_apply,slots_apply,add_assoc,
      ← add_smul,add_halves,one_smul]
  rw [d,LinearMap.comp_apply,insert_alt,insert_symbol_map a,map_sub,map_smul,z,e,
    d,LinearMap.comp_apply]
  abel

end QINilpotent.PaperII.Short.Exterior
