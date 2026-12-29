module

public import QINilpotent.PaperI.ExteriorRow.Inside
public import QINilpotent.PaperI.ExteriorPair.Powers

/-! The two comparison pairs can be based on different lifts. In each
case the original flow is the letter indexed by false. -/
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
    {N : Submodule ℝ L} {P : L →ₗ[ℝ] U} {D J : Subgroup G}
    [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    (onD : e.matches D N) (onJ : e.matches J (N ⊓ T.first.comap P))
    (raw : ∀ l X, RayPower e (fun g p => size p (f l g)) X 1)
    (b : Inside T D J (fun l g p => size p (f l g)))
    (W : Geometry.Free.Model (Bool → ℝ) k) (v : Basis Bool ℝ (Bool → ℝ))
    (X : Bool → L) (le : c ≤ k) (hx : ∀ a, X a ∈ N) (hz : P (X false) ∈ both A j)

include onD onJ raw b hx hz

theorem compare :
    let r := W.hom C le (v.constr ℝ X)
    let u := fun l g => f l (r g)
    let w := fun l g p => size p (f l g)
    Powers.System (action S r) W.e (fun a => W.i (v a)) (P ∘ X) T u →
    (P (X true) = A.e j → ∀ t : ℝ, 2/3 < t → RayPower e (w (A.p j)) (X false) t) ∧
    (P (X true) = A.s j → (∀ t : ℝ, 2/3 < t → RayPower e (w (A.p j)) (X false) t) →
      let s := sigma A J w j
      ∀ t : ℝ, s/(1+s) < t → RayPower e (w (A.x j)) (X false) t) := by
  intro r u w sys
  let : MeasurableSpace W.L := borel W.L
  let : BorelSpace W.L := ⟨rfl⟩
  let : MeasurableSpace W.G := borel W.G
  let : BorelSpace W.G := ⟨rfl⟩
  have : LocallyCompactSpace W.G := W.e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology W.G := W.e.exp.symm.secondCountableTopology
  let ν : Measure W.G := haar
  have hν := haar_log W.e W.D ν W.H.smooth
  have := haar_right W.e W.D ν W.H.smooth
  have := haar_inv W.e W.D ν W.H.smooth

  have lift (l : Dual ℝ U) (t : ℝ) (a : Bool) :
      Ray W.e u (W.i (v a)) l t ↔ RayPower e (w l) (X a) t :=
    power_on_letter C W v X le (w := w l) a
  have B : RawRows W.e (fun a => W.i (v a)) u := fun l a => (lift _ _ _).mpr (raw l (X a))
  have full (a : Bool) (t : ℝ) (ht : 1/3 < t) :=
    (lift (A.x j) t a).mpr ((b.active A j ht).ray onD (hx _) (by linarith))
  constructor
  · intro hm t ht
    exact (lift _ _ _).mp
      (passive_power A j W.H v sys hν W.substitution B full hz hm ht)
  intro hm h₀ s t ht
  have act : X true ∈ N ⊓ T.first.comap P := by
    refine ⟨hx _,?_⟩
    change P (X true) ∈ T.first
    rw [hm]
    exact A.s_mem _
  apply (lift _ _ _).mp
  refine regular_power A j W.H v sys hν W.substitution B full hz hm (b.nonneg A j)
    (fun z hz' => (lift _ _ _).mpr
      (((b.single A j).above hz').ray onJ act ((b.nonneg A j).trans hz'.le))) ?_ ht
  intro a z hz'
  apply (lift _ _ _).mpr
  cases a
  · exact h₀ z hz'
  exact (b.measured A j hz').ray onJ act (by linarith)

end Exterior

end QINilpotent.PaperI
