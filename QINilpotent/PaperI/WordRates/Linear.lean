module

public import QINilpotent.PaperI.WordRates.Gauge

/-! Subadditivity gives a linear word power for every additive coordinate. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {Ω A U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group A] [TopologicalSpace A] [AddCommGroup U] [Module ℝ U]
    {O : Origins μ A} {x : A → Ω → U}

theorem OnCompacts.word_power (h : OnCompacts μ x)
    (add : ∀ a b, x (a*b) =ᵐ[μ] fun ω => x a ω + x b (O.move a ω)) (l : Dual ℝ U) :
    WordPower (fun a p => lpNorm (fun ω => l (x a ω)) p μ) 1 := by
  intro B hB
  obtain ⟨K,hK,k⟩ := h.bound l hB
  refine ⟨K,hK,fun n hn g hg p hp ht => ?_⟩
  dsimp only
  rw [Real.rpow_one]
  induction n, hn using Nat.le_induction generalizing g with
  | base =>
    rw [pow_one] at hg
    simpa only [Nat.cast_one,mul_one] using k g hg p hp ht
  | succ n hn ih =>
    rw [pow_succ] at hg
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_mul.mp hg
    have e : (fun ω => l (x (a*b) ω)) =ᵐ[μ]
        fun ω => l (x a ω) + l (x b (O.move a ω)) :=
      (add a b).mono fun _ he => (congrArg l he).trans (map_add _ _ _)
    rw [lp_ae _ e,Nat.cast_succ,mul_add,mul_one]
    exact (lpNorm_add_le (h.all l a p ht) (le_trans (by norm_num) hp)).trans
      (add_le_add (ih _ ha) ((lp_shift p (h.all l b) (O.mp a)).le.trans (k _ hb _ hp ht)))

end QINilpotent.PaperI.Geometry
