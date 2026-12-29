module

public import QINilpotent.PaperI.TransportPrimitive.Rows

/-! On a row fixed by the outer action, the complement of the conditional projection already has a global primitive. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {J : Subgroup G} [J.Normal]
    {X Y : L} (P : Spatial S) (strong : S.Strong) (law : smoothLaw e)
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {x y z : Values U (Hilbert μ)} {B : U →ₗ[ℝ] Dual ℝ U}
    {u v : ℕ → Values U (Hilbert μ)}
variable [FiniteDimensional ℝ U] {r : Coeff e U} {R : Parallel e r.rows}
    {F : L →ₗ[ℝ] Values U (Hilbert μ)}
    {D : Submodule ℝ L}
variable {l m : Dual ℝ U} {π : G → Values U (Hilbert μ)}

namespace InnerData

variable (h : InnerData R S F J D) (fixed : ∀ X, l.comp (r.r X) = 0)
    {p : Hilbert μ} (prim : ∀ g ∈ J, S.T g p - p = R.c F S g l)
include h fixed prim
omit [FiniteDimensional ℝ L]

omit [IsProbabilityMeasure μ] in
theorem discrepancy (g : G) :
    Q S J (p + R.c F S g l - S.T g p) = p + R.c F S g l - S.T g p := by
  apply q_fixed
  intro k hk
  let a := g⁻¹*k*g
  have ha : a ∈ J := by simpa only [inv_inv] using Subgroup.Normal.conj_mem _ hk g⁻¹
  have ea : g*a = k*g := by dsimp only [a]; rw [← mul_assoc,mul_inv_cancel_left]
  have d := h.conj g ha l
  have eq : R.T g⁻¹ l = l := R.fixed_log _ (by rw [r.row,fixed,neg_zero])
  rw [ea,mul_inv_cancel_right,eq,← prim _ hk,← prim _ ha,map_sub,← S.mul,ea] at d
  rw [map_sub,map_add,← S.mul,eq_sub_of_add_eq' d]
  abel

omit [IsProbabilityMeasure μ] in
theorem remaining (g : G) :
    S.T g (p - Q S J p) =
      (p - Q S J p) + (R.c F S g l - Q S J (R.c F S g l)) := by
  have d := h.discrepancy fixed prim g
  rw [map_sub,map_add,q_comm] at d
  rw [map_sub,eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp d.symm).symm]
  abel

include strong in
omit [IsProbabilityMeasure μ] in
theorem remaining_derivative (X : L) :
    S.HasD e X (p - Q S J p) (F X l - Q S J (F X l)) := by
  unfold Action.HasD
  simp_rw [h.remaining fixed prim]
  have a := R.derivative strong F X l
  exact (a.fun_sub ((Q S J).hasFDerivAt.comp_hasDerivAt _ a)).const_add _

omit prim in
include P strong in
theorem complete (hl : l ∈ primitiveRows S J (R.forward strong F))
    (cond : ∃ x : Hilbert μ, Good x ∧ ∀ X, S.HasD e X x (Q S J (F X l))) :
    ∃ x : Hilbert μ, Good x ∧ ∀ X, S.HasD e X x (F X l) := by
  obtain ⟨p,hp,k⟩ := hl
  obtain ⟨x,hx,b⟩ := cond
  refine ⟨_,(hp.sub (hp.q P J)).add hx,fun X => ?_⟩
  have r := (h.remaining_derivative strong fixed k X).add (b X)
  rwa [sub_add_cancel] at r

end InnerData

end QINilpotent.PaperI.Transport
