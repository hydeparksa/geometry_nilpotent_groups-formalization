module

public import QINilpotent.PaperI.CommonLimit
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A scalar sequence has a uniquely prescribed value under all algebraic extensions exactly when it converges. -/
@[expose] public section
namespace QINilpotent.PaperI
open Module Filter Topology


namespace Threshold

def Extends (L : Dual ℝ (ℕ → ℝ)) := ∀ u a, Tendsto u atTop (𝓝 a) → L u = a

theorem prescribe {u : ℕ → ℝ} (h : u ∉ converging) (y : ℝ) :
    ∃ L : Dual ℝ (ℕ → ℝ), Extends L ∧ L u = y := by
  obtain ⟨L,hL⟩ := limit_exists
  obtain ⟨f,hf,zero⟩ := Submodule.exists_le_ker_of_notMem h
  refine ⟨L + ((y - L u)/f u) • f,fun z t ht => ?_,?_⟩
  · have eq : f z = 0 := zero (show z ∈ converging from ⟨t,ht⟩)
    rw [LinearMap.add_apply,LinearMap.smul_apply,eq,smul_zero,add_zero,hL z t ht]
  rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hf,add_sub_cancel]

theorem test_extensions {u : ℕ → ℝ} {a : ℝ} :
    Tendsto u atTop (𝓝 a) ↔ ∀ L : Dual ℝ (ℕ → ℝ), Extends L → L u = a := by
  refine ⟨fun h _ hL => hL u a h,fun h => ?_⟩
  by_cases hu : u ∈ converging
  · obtain ⟨b,hb⟩ := hu
    obtain ⟨L,hL⟩ := limit_exists
    rwa [← h L hL,hL u b hb]
  obtain ⟨L,hL,eq⟩ := prescribe hu (a+1)
  exact (by have := h L hL; linarith : False).elim

end Threshold

end QINilpotent.PaperI
