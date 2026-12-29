module

public import QINilpotent.PaperI.ScaleTheorem.Means

/-! The scalar errors are genuine additive cocycles in the Hilbert space. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}

variable [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace G] [IsTopologicalGroup G] {e : ExpChart G L}
    {m : ℕ} {D : CentralFiltration d m}
    [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]

namespace Cocycle
variable (F : Cocycle μ G d) {c : ℕ} {C : CentralFiltration e c}
    (P : Split C) (Q : Split D)
variable [FiniteDimensional ℝ L]
variable (A : L →ₗ[ℝ] M)
variable (S : Action G (Hilbert μ)) (η : Dual ℝ M → L →ₗ[ℝ] Hilbert μ)
variable {F P Q A S η} (v : F.FirstVelocity P Q A S η)
namespace FirstVelocity
include v

omit [IsProbabilityMeasure μ] in
theorem rule (u : Dual ℝ M) (g k : G) : F.defect Q e A u (g*k) =ᵐ[μ]
    fun ω => F.defect Q e A u g ω + F.defect Q e A u k (F.shift g ω) := by
  have hh (x y : M) : Q.pr 0 (d.product (x,y)) = Q.pr 0 x + Q.pr 0 y := by
    have r := Q.first 1 (Q.dil 1 x) (Q.dil 1 y)
    rwa [Q.prod_scale one_ne_zero,Q.dil_one,Q.dil_one,Q.dil_one] at r
  filter_upwards [F.rule g k] with ω hw
  simp only [defect,hw,hh,v.log_sum,map_add,add_sub_add_comm]

omit [IsProbabilityMeasure μ] in
theorem additive (u : Dual ℝ M) : Additive S (Scalar.integral e S (η u)) := by
  intro g k
  apply Lp.ext
  apply (v.integrated u (g*k)).symm.trans
  apply (v.rule u g k).trans
  apply EventuallyEq.trans _ (Lp.coeFn_add _ _).symm
  have hv := (F.mp g).quasiMeasurePreserving.ae (v.integrated u k)
  filter_upwards [v.integrated u g,hv,v.realise g (Scalar.integral e S (η u) k)] with ω a b c
  simp only [Pi.add_apply,Function.comp_apply,c,a]
  exact congrArg (_ + ·) b

theorem sublinear (strong : S.Strong) : F.Sublinear Q e A := by
  intro u B hB p _ ht ε he
  have h := eq_little v.spatial strong (v.all u) (v.centred u) C (v.additive u) hB p ht ε he
  filter_upwards [h] with n hn g hg
  rw [lp_ae _ (v.integrated u g)]
  exact hn g hg

omit [IsProbabilityMeasure μ] in
theorem flow_fixed (strong : S.Strong) (u : Dual ℝ M) (a : L) {y : Hilbert μ}
    (hy : ∀ t : ℝ, S.T (e.exp (t • a)) y = y) : ⟪y,η u a⟫ = 0 :=
  flow strong (v.centred u) C (v.additive u) a hy

end FirstVelocity
end Cocycle

end QINilpotent.PaperI.Scaling
