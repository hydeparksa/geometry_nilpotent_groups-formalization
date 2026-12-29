module

public import QINilpotent.PaperII.TraceCasimir.Fitting

/-! The Casimir annihilates each fixed vector. Its Fitting projection maps equivariantly onto a strictly smaller module whenever the action is non-trivial. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {F G : End K W} {x y : W}
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type*} [DecidableEq ι] {A : Datum ι} (t : Chevalley K A (End K W))

namespace Chevalley

def Stationary (x : W) := ∀ i, t.X i x = 0 ∧ t.Y i x = 0

theorem stationary_all (m : t.Stationary x) (a : t.generated) : a.val x = 0 := by
  refine LieSubalgebra.lieSpan_induction K (p := fun v _ => v x = 0)
    ?_ rfl ?_ ?_ ?_ a.property
  · rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact (m i).1
    exact (m i).2
  · intro a b _ _ ha hb
    rw [LinearMap.add_apply,ha,hb,add_zero]
  · intro c a _ ha
    rw [LinearMap.smul_apply,ha,smul_zero]
  · intro a b _ _ ha hb
    rw [Ring.lie_def,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
      ha,hb,map_zero,map_zero,sub_zero]

theorem reduce_fixed [Fintype ι] [CharZero K] [FiniteDimensional K W]
    (p : PositiveDatum A) (d : ∀ i, IntegralWeights (t.H i))
    (q : Nontrivial t.generated) (m : t.Stationary x) :
    ∃ P : End K W, P x = x ∧ P.range ≠ ⊤ ∧ ∀ a ∈ t.generated, Commute P a := by
  let b := Module.finBasis K t.generated
  let h := trace_nondegenerate t p d
  have tr : LinearMap.trace K W (casimir t h b) ≠ 0 := by
    rw [casimir_trace,Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (finrank_pos_iff.mpr q).ne'
  obtain ⟨P,e,g,r⟩ := fitting tr
  have z : casimir t h b x = 0 := by
    rw [casimir,LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [mul_apply_eq_comp]
    exact (congrArg (t.generated.incl (b i)) (t.stationary_all m (dualFrame t h b i))).trans
      (map_zero _)
  exact ⟨P,e _ z,g,fun a k => r _ (casimir_commute t h b ⟨a,k⟩)⟩

end Chevalley

end QINilpotent.PaperII.Serre
