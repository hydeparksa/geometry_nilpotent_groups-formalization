module

public import QINilpotent.PaperI.KernelList.Restrictions
public import QINilpotent.PaperI.KernelMixed.Theorem

/-! On one list spanning the sum of maximal kernels, the character
argument gives a high third potential. Read the mixed derivatives using
only the distinguished measurement on this list. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Kernels
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Geometry Ordered
open scoped Classical ENNReal
variable {U Z : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z] (T : Triple U Z)
    {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {f : Dual ℝ U → G → Hilbert μ}
    {c k : ℕ} (C : CentralFiltration e c)
    {N : Submodule ℝ L} {P : L →ₗ[ℝ] U} {D : Subgroup G} (J : Submodule ℝ U → Subgroup G)
    [IsProbabilityMeasure μ]
    (onD : e.matches D N) (onJ : ∀ F, e.matches (J F) (N ⊓ F.comap P))
    (raw : ∀ l X, RayPower e (fun g p => size p (f l g)) X 1)
    (supplied : ∀ q ≠ 0, Inputs (slice T q) e S N P D (J (slice T q).first) f)
    {α : Type*} [Fintype α] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : Geometry.Free.Model V k) (v : Basis α ℝ V) (X : α → L) (le : c ≤ k)
    (hx : ∀ a, X a ∈ N)

    (covers : Submodule.span ℝ (range (P ∘ X)) = total T)
    {q : Dual ℝ Z} (hq : q ≠ 0) {n : ℕ} (A : Diagonal (slice T q) (Fin n))
    (p : Fin n → α) (square : ∀ j, P (X (p j)) = A.s j)
    (y : α) (ex : NoPrimitive e S N P (slice T q) (P (X y)) f)

include hx onD onJ raw supplied covers hq square ex

set_option maxHeartbeats 600000 in
theorem one_list :
    let r := W.hom C le (v.constr ℝ X)
    let u := fun l g => f l (r g)
    Shared (action S r) W.e (fun j => W.i (v j)) (P ∘ X) T u →
    total T ≤ (slice T q).first := by
  intro r u R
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

  have list := weighted_letters W.substitution v (fun _ => 1) (fun _ => zero_lt_one)
  have raw' : RawRows W.e (fun j => W.i (v j)) u :=
    fun l j => (power_on_letter C W v X le (w := fun g z => size z (f l g)) j).mpr (raw l _)
  let π := v.constr ℝ (P ∘ X)
  have mark (a : α) : (P ∘ X) a = π (v a) := (v.constr_basis ℝ _ a).symm
  have cov : π.range = total T := (v.constr_range ℝ).trans covers
  have fit (l : Dual ℝ Z) (_ : Maximal T l) (hl : l ≠ 0) :
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (B : Diagonal (slice T l) ι) (t : ℝ),
        0 ≤ t ∧ t < 1 / 2 ∧
        ∀ j a, RayPower W.e (fun g z => size z (u (B.x j) g)) (W.i (v a)) t := by
    obtain ⟨n,⟨B⟩⟩ := (supplied l hl).diagonal
    exact ⟨Fin n,inferInstance,inferInstance,B,
      regular_on C W v X le hx (supplied l hl) B onD⟩
  have M := shared_high T W.H v R hν list π mark cov raw' fit q
  obtain ⟨t,t₀,t₁,act⟩ := regular_on C W v X le hx (supplied q hq) A onD
  have fresh := measured_on C W v X le hx (supplied q hq) A (onJ _) p square
  have exc := exclusion_on C W v X le hx (supplied q hq) A y rfl ex
  rw [← covers]
  apply Submodule.span_le.mpr
  rintro _ ⟨b,rfl⟩
  exact mixed A W.H v (R.sys q) hν list t₀ t₁ raw' act M p square fresh exc b

end Kernels

end QINilpotent.PaperI
