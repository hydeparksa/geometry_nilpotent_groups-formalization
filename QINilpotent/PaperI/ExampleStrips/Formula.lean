module

public import QINilpotent.PaperI.ExampleStrips.Reflection
public import QINilpotent.PaperI.ThresholdContact.Theorem

/-! Finite pairings compute the second marking on a strip sample. Reflection kills the Y coefficient. The centre has speed one and no first error. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

namespace Pattern
variable (P : Pattern)

noncomputable def change := initial e P.L.S e P.family.θ

noncomputable def q (z : Values Plane (Hilbert P.L.μ)) :=
  marking (P.change.B O) O.γ z (P.change.original O)

def ZeroParity (M : Space P.L.S) :=
  ∀ (u v : Hilbert P.L.μ), ⇑u ∘ P.L.ι =ᵐ[P.L.μ] -⇑u →
    ⇑v ∘ P.L.ι =ᵐ[P.L.μ] ⇑v → ⟪M.P u,v⟫ = 0

variable {M : Space P.L.S} {z : Values Plane (Hilbert P.L.μ)}
    (cover : P.T.Covered M) (plain : Plain e M (P.change.original O) z)

include cover plain in
theorem finite (v : V) (hv : v.2 = 0) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n,
      ⟪M.P (P.profile.displacement i π₁),P.profile.velocity k v π₂⟫)
      atTop (𝓝 (P.q z v)) := by
  have ht := P.profile.expansion.formula cover plain v hv
  simp only [Expansion.total,Expansion.velocity,map_sum,sum_inner] at ht
  simp only [inner_sum] at ht
  exact ht

include cover plain in
theorem on_Y (h : P.ZeroParity M) : P.q z Y = 0 := by
  apply tendsto_nhds_unique (P.finite cover plain Y rfl)
  have he (i k) := h _ _ (P.odd i) (P.even k)
  simp [he]

theorem on_Z (z : Values Plane (Hilbert P.L.μ)) : P.q z Z = 1 := by
  have hj (ω : P.L.Ω) : P.family.B ω 1 Z = Z :=
    Prod.ext (sub_eq_zero.mp ((P.jet ω Z).trans (by rw [show Z.1 = 0 from rfl,map_zero])))
      (P.vertical ω _ _)
  have he : P.family.θ Z = simple Z (ones P.L.μ) :=
    ((P.family.realises Z).congr (ae_of_all _ hj)).eq (ones_real _)
  have hb : P.change.B O Z = 1 := by
    change O.q (mean _ (P.family.θ Z)) = _
    rw [he,mean_const]
    rfl
  have hz : P.change.original O Z = 0 := by
    change push O.p (fluct (P.family.θ Z)) = _
    rw [fluct_apply,he,mean_const,sub_self,map_zero]
  rw [q,marking_apply,hb,hz,map_zero,smul_zero,add_zero]

theorem primitives {C : ℕ → Space P.L.S} (h : Common e C) :
    ∃! z : ℕ → Values Plane (Hilbert P.L.μ), ∀ j, Plain e (C j) (P.change.original O) (z j) :=
  Threshold.Contact.primitives P.marked h

end Pattern

end QINilpotent.PaperI.Examples.Strips
