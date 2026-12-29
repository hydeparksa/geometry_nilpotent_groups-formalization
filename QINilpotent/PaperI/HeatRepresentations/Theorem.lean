module

public import QINilpotent.PaperI.HeatRepresentations.Word

/-! The Rockland condition and the explicit heat-kernel input are independent of the universe of the representation spaces. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set
open MeasureTheory Measure PaperII PaperII.Weak Filter Topology
open scoped InnerProductSpace
open FreeAlgebra (lift lift_ι_apply)

universe v w

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] {ι : Type*} {X : ι → L} {P Q : Operator ι}
    [IsTopologicalGroup G] {law : smoothLaw e}

open Heat

/-- Every representation tested by the Rockland condition is
unitarily equivalent to a representation in any chosen universe. -/
theorem Operator.Rockland.change (h : Operator.Rockland.{v} X law P) :
    Operator.Rockland.{w} X law P := by
  intro E _ _ _ π hi hn x hx
  let _ : Small.{v} G :=
    small_of_injective ((finBasis ℝ L).equivFun.injective.comp e.exp.symm.injective)
  let _ : Small.{v} E := π.small hi hn
  obtain ⟨F,ng,ip,cc,⟨U⟩⟩ := Unitary.copy.{v} (E := E)
  have hz : π.transportVector U x = 0 := by
    refine h F (π.transport U) (π.transport_irreducible U hi) (π.transport_nontrivial U hn) _ ?_
    apply Subtype.ext
    rw [π.transport_word,hx,Submodule.coe_zero,map_zero,Submodule.coe_zero]
  apply Subtype.ext
  apply U.injective
  change U x.val = U 0
  rw [map_zero]
  exact congrArg Subtype.val hz

theorem Operator.rockland_iff :
    Operator.Rockland.{v} X law P ↔ Operator.Rockland.{w} X law P :=
  ⟨Rockland.change,Rockland.change⟩

variable [MeasurableSpace L] {ν : Measure L}
    {A : GradedScale e} {c : ℕ} {C : CentralFiltration e c}

theorem Heat.FischerRuzhansky.change (h : FischerRuzhansky.{v} A ν C X) :
    FischerRuzhansky.{w} A ν C X := by
  intro g R d p
  exact h g ⟨p.degree,p.invariant,p.homogeneous,p.self,p.positive,p.injective.change⟩

theorem Heat.fischerRuzhansky_iff :
    FischerRuzhansky.{v} A ν C X ↔ FischerRuzhansky.{w} A ν C X :=
  ⟨FischerRuzhansky.change,FischerRuzhansky.change⟩

end QINilpotent.PaperI.Estimates
