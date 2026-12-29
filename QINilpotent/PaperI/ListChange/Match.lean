module

public import QINilpotent.PaperI.ListChange.Spread

/-! A distributional identity stable under left differentiation. The
terms differentiating the small-group cutoff have zero integral. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

open Estimates

variable {G H L M : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M} {p : H →* G} (hp : Continuous p)
    (law : smoothLaw e) (law' : smoothLaw d)
    {φ : Kernel d} {ψ : Kernel e} {K : Set L} {y : G}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    {ν : Measure G} {η : Measure H} [IsHaarMeasure ν] [IsHaarMeasure η]
    {W : G → Kernel d →ₗ[ℝ] Hilbert μ} {V : Kernel e →ₗ[ℝ] Hilbert μ}

def Matches (hp : Continuous p) (law : smoothLaw e) (η : Measure H) (ν : Measure G)
    (W : G → Kernel d →ₗ[ℝ] Hilbert μ) (V : Kernel e →ₗ[ℝ] Hilbert μ) : Prop :=
  ∀ (φ : Kernel d) (ψ : Kernel e),
    Integrable (fun y => W y (slice hp law φ ψ y)) ν ∧
    (∫ y, W y (slice hp law φ ψ y) ∂ν) = (∫ h, φ.val h ∂η) • V ψ

namespace Matches

variable {hp law}

omit [BorelSpace G] [IsHaarMeasure ν] in
theorem derivative [IsMulRightInvariant η] (a : Matches hp law η ν W V) (x : M) :
    Matches hp law η ν (fun y => (W y).comp (-(testField law' univ x)))
      (V.comp (-(testField law univ (d.logHom e p hp x)))) := by
  intro φ ψ
  let T := testField law' univ x
  let U := testField law univ (d.logHom e p hp x)
  obtain ⟨i,ei⟩ := a (T φ) ψ
  obtain ⟨j,ej⟩ := a φ (U ψ)
  have eq (y : G) : ((W y).comp (-T)) (slice hp law φ ψ y) =
      -(W y (slice hp law (T φ) ψ y) + W y (slice hp law φ (U ψ) y)) := by
    rw [LinearMap.comp_apply,LinearMap.neg_apply,map_neg]
    unfold T U
    rw [slice_field,map_add]
  have z : ∫ h, (T φ).val h ∂η = 0 := field_mass law' η x φ
  rw [funext eq]
  refine ⟨(i.add j).neg,?_⟩
  rw [integral_neg,integral_add i j,ei,ej,z,zero_smul,zero_add,
    LinearMap.comp_apply,LinearMap.neg_apply,map_neg,smul_neg]

omit [BorelSpace G] [IsHaarMeasure ν] [BorelSpace H] [IsHaarMeasure η]
    [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem add {W' : G → Kernel d →ₗ[ℝ] Hilbert μ} {V' : Kernel e →ₗ[ℝ] Hilbert μ}
    (a : Matches hp law η ν W V) (b : Matches hp law η ν W' V') :
    Matches hp law η ν (W+W') (V+V') := by
  intro φ ψ
  obtain ⟨i,ei⟩ := a φ ψ
  obtain ⟨j,ej⟩ := b φ ψ
  refine ⟨i.add j,?_⟩
  simp only [Pi.add_apply,LinearMap.add_apply,integral_add i j,ei,ej,smul_add]

omit [BorelSpace G] [IsHaarMeasure ν] [BorelSpace H] [IsHaarMeasure η]
    [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem smul (a : Matches hp law η ν W V) (c : ℝ) :
    Matches hp law η ν (c • W) (c • V) := by
  intro φ ψ
  obtain ⟨i,ei⟩ := a φ ψ
  refine ⟨i.smul c,?_⟩
  simp only [Pi.smul_apply,LinearMap.smul_apply,integral_smul,ei,smul_comm c]

end Matches

end QINilpotent.PaperI.Transfer
