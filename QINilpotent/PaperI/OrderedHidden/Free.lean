module

public import QINilpotent.PaperI.OrderedHidden.Trial

/-! The two endpoint powers on the original physical direction follow
by looking at the free comparison on just the required three letters. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Geometry
open scoped Classical ENNReal
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (A : Diagonal T ι)
    {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {f : Dual ℝ U → G → Hilbert μ}
    {c k : ℕ} (C : CentralFiltration e c)
    {N : Submodule ℝ L} {P : L →ₗ[ℝ] U} {D J : Subgroup G}
    (onD : e.matches D N) (onJ : e.matches J (N ⊓ T.first.comap P))
    (raw : ∀ l X, RayPower e (fun g p => size p (f l g)) X 1)
    (rates : Rates T D J (fun l g p => size p (f l g))) (rad : radical T = T.first)
    (W : Geometry.Free.Model (Fin 3 → ℝ) k)
    (v : Basis (Fin 3) ℝ (Fin 3 → ℝ)) (X : Fin 3 → L) (le : c ≤ k)
    (hx : ∀ a, X a ∈ N) (j : ι) (hid : P (X 0) ∈ T.common) (square : P (X 2) = A.s j)

namespace Hidden
include onD onJ raw rates rad hx j hid square

variable [FiniteDimensional ℝ U] [IsProbabilityMeasure μ]

theorem from_comparison (lift : P (X 1) = A.e j) :
    let r := W.hom C le (v.constr ℝ X)
    let u := fun l g => f l (r g)
    Powers.System (action S r) W.e (fun a => W.i (v a)) (P ∘ X) T u →
    RayPower e (fun g p => size p (f (A.x j) g)) (X 0) (1/4) ∧
    RayPower e (fun g p => size p (f (A.p j) g)) (X 0) (1/2) := by
  intro r u sys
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
  have list := weighted_letters W.substitution v weights positive
  obtain ⟨t,s,B⟩ := trial A C onD onJ raw rates rad W v X le hx j hid square
  obtain ⟨a,b⟩ := powers W.H v sys hν list B j hid square lift
  exact ⟨(power_on_letter C W v X le (w := fun g p => size p (f (A.x j) g)) 0).mp a,
    (power_on_letter C W v X le (w := fun g p => size p (f (A.p j) g)) 0).mp b⟩

end Hidden

end Ordered

end QINilpotent.PaperI
