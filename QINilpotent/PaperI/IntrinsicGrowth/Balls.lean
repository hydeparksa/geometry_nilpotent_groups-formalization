module

public import QINilpotent.PaperI.IntrinsicGrowth.Letters

/-! Changing between compact word balls and the half-length estimates. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group A] {B : Set A} [TopologicalSpace A] (O : Origins μ A)
    {U : Type*} [AddCommGroup U] [Module ℝ U] {x : A → Ω → U}

namespace Alphabet

theorem short [IsTopologicalGroup A] (hB : IsCompact B) (h : OnCompacts μ x) :
    LocalGrowth μ (halve O B).size (fun w => x (point w)) := by
  have hc := hB.insert (1 : A)
  have hc' : IsCompact ((insert 1 B)^3) := by
    rw [pow_succ,pow_two]
    exact (hc.mul hc).mul hc
  apply h.along (fun w : {w // (halve O B).size w ≤ 2} => point w.val) hc'
  intro w
  have hw : w.val.length - 1 ≤ 2 := by
    exact_mod_cast (show ((w.val.length - 1 : ℕ) : ℝ) ≤ 2 from w.property)
  exact Set.pow_subset_pow (subset_insert _ _) (mem_insert _ _) (by omega) (mem w.val)

theorem linear (hB : IsCompact B) (h : OnCompacts μ x)
    (add : ∀ a b, x (a*b) =ᵐ[μ] fun ω => x a ω + x b (O.move a ω)) :
    Growth μ (halve O B).size 1 (fun w => x (point w)) := by
  intro l
  obtain ⟨K,hK,k⟩ := h.word_power (O := O) add l _ (hB.insert (1 : A))
  refine ⟨fun w => h.all _ _,_,hK.scale (by norm_num : (0 : ℝ) ≤ 2),
    fun w R hR hw p hp ht => ?_⟩
  let n := w.length - 1 + 1
  have hg : point w ∈ (insert 1 B)^n :=
    Set.pow_subset_pow (subset_insert _ _) (mem_insert _ _) (by dsimp only [n]; omega) (mem w)
  have hn : (n : ℝ) ≤ 2*R := by
    change ((w.length - 1 : ℕ) : ℝ) ≤ R at hw
    rw [show (n : ℝ) = ((w.length-1 : ℕ) : ℝ) + 1 by simp [n]]
    linarith
  refine (k _ (Nat.succ_pos _) _ hg p hp ht).trans ?_
  rw [Real.rpow_one,Real.rpow_one,mul_comm 2 (K p),mul_assoc]
  exact mul_le_mul_of_nonneg_left hn (hK.nonneg _)

include O in
theorem recover {a : ℝ} (h : ∀ B : Set A, IsCompact B →
    Growth μ (halve O B).size a (fun w => x (point w))) (l : Dual ℝ U) :
    WordPower (fun g p => lpNorm (fun ω => l (x g ω)) p μ) a := by
  intro B hB
  obtain ⟨K,hK,k⟩ := (h B hB l).estimate
  refine ⟨K,hK,fun n hn g hg p hp ht => ?_⟩
  obtain ⟨w,hw,rfl⟩ := represent hg
  exact k w n (by exact_mod_cast hn) (Nat.cast_le.mpr (by omega : w.length - 1 ≤ n)) p hp ht

end Alphabet

end QINilpotent.PaperI.Geometry
