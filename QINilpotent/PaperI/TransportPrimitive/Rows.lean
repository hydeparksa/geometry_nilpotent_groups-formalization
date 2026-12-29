module

public import QINilpotent.PaperI.TransportCocycle.Conjugation

/-! Rows with a stationary subgroup primitive form a subspace invariant under the outer row action. -/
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

def primitiveRows (S : Action G (Hilbert μ)) (J : Subgroup G)
    (π : G → Values U (Hilbert μ)) : Submodule ℝ (Dual ℝ U) where
  carrier := {l | ∃ x : Hilbert μ, Good x ∧ ∀ g ∈ J, S.T g x - x = π g l}
  zero_mem' := ⟨0,Good.zero,fun g _ => by rw [map_zero,sub_zero,map_zero]⟩
  add_mem' := by
    rintro l m ⟨x,hx,a⟩ ⟨y,hy,b⟩
    refine ⟨x+y,hx.add hy,fun g hg => ?_⟩
    rw [map_add,map_add,← a g hg,← b g hg]
    abel
  smul_mem' := by
    rintro t l ⟨x,hx,a⟩
    refine ⟨t • x,hx.smul t,fun g hg => ?_⟩
    rw [map_smul,map_smul,← a g hg,smul_sub]

namespace InnerData

variable (h : InnerData R S F J D)
include h P strong
omit [FiniteDimensional ℝ L]

theorem primitive_motion
    (hl : l ∈ primitiveRows S J (R.forward strong F)) (g : G) :
    R.T g⁻¹ l ∈ primitiveRows S J (R.forward strong F) := by
  obtain ⟨x,hx,a⟩ := hl
  have b (k : G) (hk : k ∈ J) : S.T (g*k*g⁻¹) (x + R.c F S g l) - (x + R.c F S g l) =
      S.T g (R.c F S k (R.T g⁻¹ l)) := by
    have d := h.conj g hk l
    have c : S.T (g*k*g⁻¹) x - x = R.c F S (g*k*g⁻¹) l :=
      a _ (Subgroup.Normal.conj_mem _ hk g)
    rw [← c] at d
    rw [map_add,eq_sub_of_add_eq' d]
    abel
  refine ⟨_,(hx.add (h.forward P strong g l)).shift P g⁻¹,fun k hk => ?_⟩
  have d := congrArg (S.T g⁻¹) (b k hk)
  rw [map_sub,← S.mul,← S.mul,inv_mul_cancel,S.one,← mul_assoc,inv_mul_cancel_left] at d
  rw [← S.mul]
  exact d

theorem primitive_stable (hl : l ∈ primitiveRows S J (R.forward strong F)) (X : L) :
    l.comp (r.r X) ∈ primitiveRows S J (R.forward strong F) := by
  have d : Speed (fun t : ℝ => R.T (e.exp (t • X))⁻¹ l) (l.comp (r.r X)) 0 := by
    intro f
    have a := R.backward X l 0 f
    rw [zero_smul,e.zero,inv_one,map_one,one_apply_eq_self,r.row,neg_neg] at a
    exact a
  exact d.belongs (fun _ => h.primitive_motion P strong hl _)

end InnerData

end QINilpotent.PaperI.Transport
