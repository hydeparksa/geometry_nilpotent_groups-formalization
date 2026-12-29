module

public import QINilpotent.PaperI.ExteriorRow.Rays

/-! The inverse image of the row kernel is spanned by the double kernel
and one passive lift. Apply the word bound with these directions. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Geometry Ordered
open scoped Classical ENNReal
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (A : Ordered.Diagonal T ι) (j : ι)
    {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {f : Dual ℝ U → G → Hilbert μ}
    {c k : ℕ} (C : CentralFiltration e c)
    {N : Submodule ℝ L} {P : L →ₗ[ℝ] U} {D J H : Subgroup G}
    {w : Dual ℝ U → G → ℝ≥0∞ → ℝ}

include C in
theorem extend_power (onD : e.matches D (N ⊓ (A.x j).ker.comap P))
    (l : Length D (w (A.x j))) {Y : L} (hy : Y ∈ N) (hs : P Y = A.s j)
    {r : ℝ} (hr : 0 ≤ r) (pas : RayPower e (w (A.x j)) Y r)
    (other : ∀ X ∈ N ⊓ (both A j).comap P, RayPower e (w (A.x j)) X r) :
    PowerOn D (w (A.x j)) r := by
  let K := N ⊓ (A.x j).ker.comap P
  let B := N ⊓ (both A j).comap P
  let X : Option B → L := fun o => o.elim Y Subtype.val
  have inside (a) : X a ∈ K := by
    cases a with
    | none =>
      refine ⟨hy,?_⟩
      change A.x j (P Y) = 0
      rw [hs,A.xs]
    | some x => exact ⟨x.property.1,x.property.2.1⟩
  have power (a) : RayPower e (w (A.x j)) (X a) r := by
    cases a with
    | none => exact pas
    | some x => exact other _ x.property
  refine intrinsic_span l onD C hr inside ?_ power
  intro x hx
  let t := A.p j (P x)
  have rest : x - t • Y ∈ B := by
    refine ⟨N.sub_mem hx.1 (N.smul_mem t hy),?_⟩
    change P (x - t • Y) ∈ both A j
    rw [map_sub,map_smul,hs]
    exact Exterior.split A j hx.2
  let W := Submodule.span ℝ (range X)
  have h₁ : x - t • Y ∈ W := Submodule.subset_span ⟨some ⟨_,rest⟩,rfl⟩
  have h₂ : Y ∈ W := Submodule.subset_span ⟨none,rfl⟩
  exact sub_add_cancel x (t • Y) ▸ W.add_mem h₁ (W.smul_mem t h₂)

end Exterior

end QINilpotent.PaperI
