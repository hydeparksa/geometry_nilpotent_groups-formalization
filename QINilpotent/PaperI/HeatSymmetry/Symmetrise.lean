module

public import QINilpotent.PaperI.HeatSymmetry.Coefficient

/-! Symmetrising a positive operator preserves all smooth-vector actions as well as the Schwartz action. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set
open MeasureTheory Measure PaperII PaperII.Weak Filter Topology Metric
open scoped SchwartzMap ContDiff
open FreeAlgebra (lift lift_ι_apply)
open Operator Heat

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] {ι : Type*} {X : ι → L} {P Q : Operator ι}
    [MeasurableSpace L] [BorelSpace L] {ν : Measure L} [IsAddHaarMeasure ν]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    (H : Stratified e δ i c)

namespace Unitary
attribute [local instance] InnerProductSpace.complexToReal

omit [MeasurableSpace L] [BorelSpace L] in
theorem same {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : Unitary G E) (law : smoothLaw e)
    (h : onK law X P = onK law X Q) :
    lift ℝ (fun j => π.derived law (X j)) P = lift ℝ (fun j => π.derived law (X j)) Q := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro l
  obtain ⟨φ,k⟩ := π.coefficient l x
  have a := (π.coefficient_word law l X P x φ k).eq_of_nhds
  have b := (π.coefficient_word law l X Q x φ k).eq_of_nhds
  rw [h,π.one] at a
  rw [π.one] at b
  exact a.symm.trans b

end Unitary

namespace Operator

noncomputable def symmetrise (P : Operator ι) : Operator ι := (2:ℝ)⁻¹ • (P + adj P)

theorem symmetrise_self (P : Operator ι) : adj (symmetrise P) = symmetrise P := by
  rw [symmetrise,map_smul,map_add,adj_adj,add_comm]

theorem Positive.symmetrise_test (p : Positive ν H.central.smooth X P) :
    onK H.central.smooth X (symmetrise P) = onK H.central.smooth X P := by
  rw [symmetrise,map_smul,map_add,p.self H,← two_smul ℝ,inv_smul_smul₀ two_ne_zero]

theorem Positive.symmetrise_schwartz (p : Positive ν H.central.smooth X P) :
    onS H.central X (symmetrise P) = onS H.central X P := by
  apply ContinuousLinearMap.ext
  intro f
  apply mixed_separates (ν := ν) (e := e)
  intro φ
  rw [spatial_adjoint ν H X,spatial_adjoint ν H X,symmetrise_self,
    p.symmetrise_test H,p.self H]

universe w

theorem Positive.symmetrise_rockland (p : Positive ν H.central.smooth X P)
    (k : Rockland.{w} X H.central.smooth P) :
    Rockland.{w} X H.central.smooth (symmetrise P) := by
  intro E _ _ _ π hi hn x hx
  rw [π.same H.central.smooth (p.symmetrise_test H)] at hx
  exact k E π hi hn x hx

end Operator

end QINilpotent.PaperI.Estimates
