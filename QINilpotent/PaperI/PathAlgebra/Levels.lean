module

public import QINilpotent.PaperI.PathAlgebra.Kernels

/-! The same bracket conditions cover the third reading and the exceptional fourth reading. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Submodule LieSubmodule

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {U W Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z]
    (V : Piece N (second N) U) (T : Piece (second N) (third N) W) (q : H →ₗ[ℝ] Z)
variable {D : Type*} [AddCommGroup D] [Module ℝ D]
    (P : Piece (third N) (fourth N) Z) (Q : Piece (fourth N) (fifth N) D)
    {E : Submodule ℝ U}

theorem fast_third : Fast V P.p ⊤ where
  stop x hx := P.kill x (fifth_le N hx)
  last _ hc _ _ hz := P.kill _ (lie_mem_lie hc hz)
  pair _ hc _ _ hy := ⟨lie_mem_lie hc hy,fun _ hx =>
    ⟨lie_mem_lie hx (lie_mem_lie hc hy),fun _ ha =>
      P.kill _ (lie_mem_lie ha (lie_mem_lie hx (lie_mem_lie hc hy)))⟩⟩

include T in
theorem fast_fourth : Fast V Q.p (tensor V P.p).common where
  stop := Q.kill
  last _ hc hz _ hw := Q.kill _ (common_third V T P hc hz hw)
  pair _ hc hz _ hy := ⟨lie_mem_lie hc hy,fun _ hx =>
    ⟨lie_mem_lie hx (lie_mem_lie hc hy),fun _ ha =>
      Q.kill _ (lie_mem_lie ha (common_pair V T P hc hz hy hx))⟩⟩

theorem silent_bracket {x y : H} (hx : x ∈ second N) (hy : y ∈ silentTwo N q) :
    q ⁅x,y⁆ = 0 := by
  have hh : (second N).toSubmodule ≤ LinearMap.ker (q.comp ((bracket H).flip y)) := by
    rw [second,lieIdeal_oper_eq_linear_span',span_le]
    rintro _ ⟨a,ha,b,hb,rfl⟩
    change q ⁅⁅a,b⁆,y⁆ = 0
    rw [lie_lie,map_sub,(hy.2 _ hb).2 _ ha,(hy.2 _ ha).2 _ hb,sub_zero]
  exact hh hx

end QINilpotent.PaperI.Detection
