module

public import QINilpotent.PaperI.WordRates.Pull

/-! Uniform polynomial moments on compact sets, tested by all linear forms. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise



variable {Ω A U V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [TopologicalSpace A] [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]

def OnCompacts (μ : Measure Ω) (x : A → Ω → U) :=
  ∀ B : Set A, IsCompact B → Growth μ (fun _ : B => 0) 0 (fun a => x a.val)

namespace OnCompacts
variable {x : A → Ω → U}

theorem along {I : Type*} (h : OnCompacts μ x) (g : I → A)
    {B : Set A} (hB : IsCompact B) (b : ∀ i, g i ∈ B) :
    Growth μ (fun _ : I => 0) 0 (fun i => x (g i)) :=
  (h _ hB).move (fun i => (⟨g i,b i⟩ : B)) fun _ => le_rfl

theorem linear (h : OnCompacts μ x) (l : U →ₗ[ℝ] V) :
    OnCompacts μ (fun g ω => l (x g ω)) :=
  fun B hB => (h B hB).linear l

theorem comp {Y : Type*} [TopologicalSpace Y] (h : OnCompacts μ x)
    {g : Y → A} (hg : Continuous g) : OnCompacts μ (fun i => x (g i)) :=
  fun B hB => h.along (fun i : B => g i.val) (hB.image hg) fun i => mem_image_of_mem g i.property

theorem all (h : OnCompacts μ x) (l : Dual ℝ U) (g : A) :
    HasMoments μ (fun ω => l (x g ω)) :=
  (h _ (isCompact_singleton (x := g)) l).all ⟨g,rfl⟩

theorem bound (h : OnCompacts μ x) (l : Dual ℝ U) {B : Set A} (hB : IsCompact B) :
    ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧
      ∀ g ∈ B, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → lpNorm (fun ω => l (x g ω)) p μ ≤ K p := by
  obtain ⟨K,hK,k⟩ := (h B hB l).estimate
  refine ⟨K,hK,fun g hg p hp ht => ?_⟩
  simpa only [Real.rpow_zero,mul_one] using k ⟨g,hg⟩ 1 le_rfl zero_le_one p hp ht

end OnCompacts

end QINilpotent.PaperI.Geometry
