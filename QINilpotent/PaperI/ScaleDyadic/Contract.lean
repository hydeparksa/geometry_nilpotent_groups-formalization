module

public import QINilpotent.PaperI.ScaleCocycle.Bounds

/-! A contraction with a vanishing forcing term. Bounds at any one fixed scale may depend on that scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise



theorem contract {I : Type*} {l : Filter I} {a b : ℕ → I → ℝ}
    (pos : ∀ n i, 0 ≤ a n i) (bounded : ∀ n, ∃ M, ∀ᶠ i in l, a n i ≤ M)
    (step : ∀ n i, a (n+1) i ≤ a n i / 2 + b n i)
    (small : Tendsto (fun p : ℕ × I => b p.1 p.2) (atTop ×ˢ l) (𝓝 0)) :
    Tendsto (fun p : ℕ × I => a p.1 p.2) (atTop ×ˢ l) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le (pos _ _),?_⟩
  intro ε he
  obtain ⟨pa,hpa,pb,hpb,h⟩ := eventually_prod_iff.mp
    (small.eventually (gt_mem_nhds (show (0:ℝ) < ε / 4 by positivity)))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hpa
  obtain ⟨M,hM⟩ := bounded N
  have decay := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const M
  rw [zero_mul] at decay
  obtain ⟨K,hK⟩ := eventually_atTop.1 (decay.eventually (gt_mem_nhds (half_pos he)))
  filter_upwards [(eventually_ge_atTop (N+K)).prod_mk (hpb.and hM)] with p hp
  obtain ⟨n,i⟩ := p
  obtain ⟨hn,hi,mi⟩ := hp
  have est (k : ℕ) : a (N+k) i ≤ (1/2 : ℝ)^k * M + ε / 2 := by
    induction k with
    | zero => rw [pow_zero,one_mul,Nat.add_zero]; linarith
    | succ k ih =>
      have hh : b (N+k) i < ε/4 := h (hN _ (Nat.le_add_right _ _)) hi
      rw [← Nat.add_assoc,pow_succ]
      exact (step _ _).trans (by linarith)
  change N+K ≤ n at hn
  change a n i < ε
  have hh : (1/2:ℝ)^(n-N) * M < ε/2 := hK _ (by omega)
  have he' := est (n-N)
  rw [Nat.add_sub_of_le (by omega : N ≤ n)] at he'
  linarith

end QINilpotent.PaperI.Scaling
