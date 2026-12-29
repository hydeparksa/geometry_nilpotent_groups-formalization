module

public import QINilpotent.PaperI.RelatorGrowth.Ray

/-! The restricted cocycle inherits the compact bounds. Its projected moments agree with those of the given cocycle on the matched subgroup. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

universe u
variable {Ω T : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A R M : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {d : ExpChart R M} {m : ℕ} (Q : CentralFiltration d m)
    {a : ExpChart A T} {n : ℕ} (P : CentralFiltration a n)
    {F : Cocycle μ A d}
    {θ : T →ₗ[ℝ] Values M (Hilbert μ)}

variable {U : Submodule ℝ T} {N : Submodule ℝ M} {J : Subgroup A} {K : Subgroup R}
    (mJ : a.matches J U) (mK : d.matches K N)
    (Y : Split (restrict P mJ)) (X : Split (restrict Q mK))
    (s : Cocycle.InnerComparison mJ mK P Q Y X F θ)
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (q : M →ₗ[ℝ] Z)

    (hc : OnCompacts μ F.b)

include s hc in
theorem inner_power {k : ℕ} (kills : ∀ v ∈ series (restrict Q mK) k, q v.val = 0)
    (l : Dual ℝ Z) :
    PowerOn J (fun g p => lpNorm (fun ω => l (q (F.b g ω))) p μ) (k : ℝ) := by
  obtain ⟨h,_⟩ := s
  have hh : OnCompacts μ (Cocycle.narrow mK Q.smooth h).b :=
    (hc.comp (g := fun g : J => g.val) continuous_subtypeVal).linear (Cocycle.back N)
  have he : (fun (g : J) p => lpNorm (fun ω => l (q (F.b g.val ω))) p μ) =
      fun g p => lpNorm (fun ω => l (q ((Cocycle.narrow mK Q.smooth h).b g ω).val)) p μ := by
    funext g p
    exact lp_ae p ((Cocycle.narrow_ae mK Q.smooth h g).symm.mono
      fun _ e => congrArg (fun x => l (q x)) e)
  unfold PowerOn
  rw [he]
  exact intrinsic_power X hh (q.comp N.subtype) kills l

end QINilpotent.PaperI.Geometry
