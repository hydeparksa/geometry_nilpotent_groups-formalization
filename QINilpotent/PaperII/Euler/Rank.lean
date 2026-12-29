module

public import QINilpotent.PaperII.Euler.Fixed

/-! The dimension formula in one degree. The fixed classes are taken in
the quotient of all chains by the boundaries, with representatives in the kernel. -/
@[expose] public section
namespace QINilpotent.PaperII.Euler
open Module Filter Topology Set Metric Forms Homology MeasureTheory Measure
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {C E F : Type*} [Group C] [TopologicalSpace C]
    [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    [MeasurableSpace C] [BorelSpace C] [IsTopologicalGroup C] [CompactSpace C]
    (μ : Measure C) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    [Module.Finite ℝ E] [Module.Finite ℝ F]

namespace CompactAction

variable (ρ : CompactAction C E) (σ : CompactAction C F)
    (d : E →ₗ[ℝ] F) (B : Submodule ℝ E)

noncomputable def fixedDimension : ℕ := by
  let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  exact finrank ℝ ((ρ.constantOn B.mkQ ⊓ LinearMap.ker d : Submodule ℝ E).map B.mkQ)

include μ

theorem dimension (h : ρ.respects σ d) (hb : B ≤ LinearMap.ker d) :
    finrank ℝ ρ.fixed = ρ.fixedDimension d B + finrank ℝ (B ⊓ ρ.fixed : Submodule ℝ E) +
      finrank ℝ (LinearMap.range d ⊓ σ.fixed : Submodule ℝ F) := by
  let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  have hz := rank_restriction (ρ.fixed ⊓ LinearMap.ker d : Submodule ℝ E) B.mkQ
  rw [Submodule.ker_mkQ,inf_assoc,inf_eq_right.mpr hb,inf_comm ρ.fixed B] at hz
  dsimp only [fixedDimension]
  rw [ρ.fixed_representative μ σ d h B.mkQ,hz,← ρ.image μ σ d h,add_comm]
  exact (rank_restriction ρ.fixed d).symm

theorem exists_cycle (h : ρ.respects σ d) (hn : ρ.fixedDimension d B ≠ 0) :
    ∃ x ∈ ρ.fixed, d x = 0 ∧ x ∉ B := by
  let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  dsimp only [fixedDimension] at hn
  rw [ρ.fixed_representative μ σ d h B.mkQ] at hn
  by_contra! hbad
  apply hn
  rw [Submodule.finrank_eq_zero]
  apply eq_bot_iff.mpr
  rintro _ ⟨x,⟨hx,hz⟩,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero B).mpr (hbad x hx hz)

end CompactAction

end QINilpotent.PaperII.Euler
