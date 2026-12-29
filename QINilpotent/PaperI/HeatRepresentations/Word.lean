module

public import QINilpotent.PaperI.HeatRepresentations.Transport

/-! The same germ evaluates a derived operator before and after the unitary identification. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set
open MeasureTheory Measure PaperII PaperII.Weak Filter Topology
open scoped InnerProductSpace
open FreeAlgebra (lift lift_ι_apply)

namespace Unitary

universe w
variable {G E : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (π : Unitary G E)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (U : E ≃ₗᵢ[ℂ] F)
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [IsTopologicalGroup G] [FiniteDimensional ℝ L] (law : smoothLaw e)

attribute [local instance] InnerProductSpace.complexToReal

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
noncomputable def transportVector (x : π.vectors e) : (π.transport U).vectors e :=
  ⟨U x.val,by
    change smooth e (fun y => (π.transport U).act y (U x.val))
    simp_rw [π.transport_apply]
    exact (U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp
      (π.orbit_smooth x)⟩

theorem transport_word {ι : Type*} (X : ι → L) (P : Operator ι) (x : π.vectors e) :
    (lift ℝ (fun j => (π.transport U).derived law (X j)) P (π.transportVector U x)).val =
      U (lift ℝ (fun j => π.derived law (X j)) P x).val := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro l
  let l' : E →L[ℝ] ℝ := l.comp (U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)
  obtain ⟨φ,k⟩ := π.coefficient l' x
  have k' : φ.val =ᶠ[𝓝 1] fun y => l ((π.transport U).act y (π.transportVector U x).val) := by
    change φ.val =ᶠ[𝓝 1] fun y => l ((π.transport U).act y (U x.val))
    simp_rw [π.transport_apply]
    exact k
  have a := (π.coefficient_word law l' X P x φ k).eq_of_nhds
  have b := ((π.transport U).coefficient_word law l X P _ φ k').eq_of_nhds
  rw [π.one] at a
  rw [(π.transport U).one] at b
  exact b.symm.trans a

end Unitary

end QINilpotent.PaperI.Estimates
