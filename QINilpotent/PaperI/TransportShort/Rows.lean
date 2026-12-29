module

public import QINilpotent.PaperI.TransportAction.Rows
public import QINilpotent.PaperI.TransportCost.Windows

/-! The obstruction space is the span of the two-slot readings. Equivalently, it is the annihilator of their common kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

open Detection Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {A B : Submodule ℝ U}

def obstruction (T : Triple U ℝ) (A B : Submodule ℝ U) : Submodule ℝ (Dual ℝ U) :=
  Submodule.span ℝ {l | ∃ i ∈ A, ∃ y ∈ B, l = (T.T i).flip y}

theorem mixed_eq (T : Triple U ℝ) (B : Submodule ℝ U) :
    mixed T B = obstruction T B B := rfl

theorem obstruction_top (T : Triple U ℝ) (B : Submodule ℝ U) :
    obstruction T ⊤ B = Traces.third T B := by
  simp only [obstruction,Traces.third,Submodule.mem_top,true_and]

theorem obstruction_kernel {x : U} :
    x ∈ (obstruction T A B).dualCoannihilator ↔ ∀ i ∈ A, ∀ y ∈ B, T.T i y x = 0 := by
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro h i hi y hy
    rw [T.skew,neg_eq_zero]
    exact h _ (Submodule.subset_span ⟨i,hi,y,hy,rfl⟩)
  intro h l hl
  induction hl using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨i,hi,y,hy,rfl⟩ := hl
    rw [LinearMap.flip_apply,T.skew,h _ hi _ hy,neg_zero]
  | zero => rfl
  | add _ _ _ _ a b => rw [LinearMap.add_apply,a,b,zero_add]
  | smul _ _ _ a => rw [LinearMap.smul_apply,a,smul_zero]

theorem obstruction_mem [FiniteDimensional ℝ U] {l : Dual ℝ U} :
    l ∈ obstruction T A B ↔
      ∀ x, (∀ i ∈ A, ∀ y ∈ B, T.T i y x = 0) → l x = 0 := by
  simp_rw [← obstruction_kernel]
  rw [← Submodule.mem_dualAnnihilator,Subspace.dualCoannihilator_dualAnnihilator_eq]

theorem obstruction_range {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {J : Submodule ℝ L} {M : L →ₗ[ℝ] U} (onto : ∀ y, ∃ X ∈ J, M X = y) :
    obstruction T A B ≤ LinearMap.range (target T M A (J ⊓ B.comap M)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,y,hy,rfl⟩
  obtain ⟨X,hX,rfl⟩ := onto y
  exact flip_target hi (show X ∈ J ⊓ B.comap M from ⟨hX,hy⟩)

end QINilpotent.PaperI.Transport
