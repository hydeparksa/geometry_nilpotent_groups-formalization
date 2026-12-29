module

public import QINilpotent.PaperI.AreaSquare.Tests

/-! Removing one scalar moment constraint by subtracting a fixed test. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {d u : ℝ} {w v : Family e μ}
variable {T : Submodule ℝ (Kernel e)} {K : Set L} {φ : Kernel e}

def ControlledMoment (l : Kernel e →ₗ[ℝ] ℝ) :=
  ∀ K : Set L, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ φ : Kernel e, Supported K φ → SmallTest 0 1 φ → |l φ| ≤ C

theorem UniformTests.remove {l : Kernel e →ₗ[ℝ] ℝ} (h : UniformTests (T ⊓ LinearMap.ker l) w)
    (hl : ControlledMoment l) (fixed : ∀ ψ ∈ T, Squares (fun n => w n ψ)) : UniformTests T w := by
  by_cases hz : ∀ ψ ∈ T, l ψ = 0
  · have he : T ⊓ LinearMap.ker l = T := inf_eq_left.mpr fun ψ hψ => hz ψ hψ
    rwa [he] at h
  push Not at hz
  obtain ⟨ψ,hψ,hp⟩ := hz
  let k := (l ψ)⁻¹ • ψ
  have hk : k ∈ T := T.smul_mem _ hψ
  have he : l k = 1 := by unfold k; rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hp]
  intro K hK
  obtain ⟨C,hC,hc⟩ := hl K hK
  obtain ⟨b,M,hM,hb⟩ := h.bound (hK.union (value_compact k).isCompact)
  obtain ⟨D,hD,hd⟩ := exists_smallTest k b
  let A := 1+C*D
  have ha : 0 < A := by unfold A; positivity
  refine ⟨b,_,(hM.smul A).add ((fixed k hk).abs.smul C),fun φ ht hs hφ n => ?_⟩
  have hu := hc φ hs (hφ.mono (Nat.zero_le _) le_rfl)
  let χ := φ + -(l φ • k)
  have ht' : χ ∈ T ⊓ LinearMap.ker l := by
    refine ⟨T.add_mem ht (T.neg_mem (T.smul_mem _ hk)),?_⟩
    change l χ = 0
    simp [χ,he]
  have hs' : Supported (K ∪ tsupport (value k)) χ :=
    (hs.mono subset_union_left).add ((Supported.smul (φ := k) subset_union_right _).neg)
  have hj : SmallTest b A χ := (hφ.add (hd.smul (l φ)).neg).mono le_rfl
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (by linarith)))
  have hh := hb χ ht' hs' A ha hj n
  have eq : w n φ = w n χ + l φ • w n k := by
    simp [χ]
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add hh ?_)
  rw [abs_smul_eq]
  exact smul_le_smul_of_nonneg_right hu (abs_nonneg _)

end QINilpotent.PaperI.Areas
