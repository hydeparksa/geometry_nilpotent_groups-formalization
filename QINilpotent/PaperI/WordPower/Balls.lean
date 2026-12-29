module

public import QINilpotent.PaperI.WordPower.Dyadic

/-! Intrinsic powers on all compact word balls, with a single exponent. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C) [FiniteDimensional ℝ L]
    {w : G → ℝ≥0∞ → ℝ} (l : Length ⊤ w) {a b : ℝ}
variable {gate : ℝ → Prop} (raw : ∀ X : L, ∃ a : ℝ, 0 ≤ a ∧ gate a ∧ RayPower e w X a)

def WordPower {G : Type*} [Group G] [TopologicalSpace G] (w : G → ℝ≥0∞ → ℝ) (a : ℝ) :=
  ∀ B : Set G, IsCompact B → ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧
    ∀ n : ℕ, 1 ≤ n → ∀ g ∈ B^n, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → w g p ≤ K p * (n:ℝ)^a

def PowerOn {G : Type*} [Group G] [TopologicalSpace G] (D : Subgroup G)
    (w : G → ℝ≥0∞ → ℝ) (a : ℝ) := WordPower (fun g : D => w g.val) a

def GainOn {G : Type*} [Group G] [TopologicalSpace G] (D : Subgroup G)
    (w : G → ℝ≥0∞ → ℝ) := ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ PowerOn D w a

theorem dyadic_index (N n : ℕ) (hn : 1 ≤ n) :
    ∃ j : ℕ, N ≤ j ∧ n ≤ 2^j ∧ radius j ≤ (radius N * 2) * n := by
  obtain ⟨i,hi,hl⟩ := exists_nat_pow_near hn (by decide : 1 < (2:ℕ))
  refine ⟨N+(i+1),by omega,hl.le.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  have he : (2:ℝ)^i ≤ n := by exact_mod_cast hi
  rw [radius_eq,radius_eq,pow_add,pow_succ',← mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

include P l raw in
theorem Split.word_power : ∃ a : ℝ, 0 ≤ a ∧ gate a ∧ WordPower w a := by
  obtain ⟨a,K,ha,hg,hK,hl⟩ := P.estimate_local l raw
  refine ⟨a,ha,hg,fun B hB => ?_⟩
  obtain ⟨J,hJ,hj⟩ := P.estimate_dyadic l hK hl (hB.insert (1:G))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hj
  have hr := radius_pos N
  refine ⟨_,hJ.scale (by positivity : 0 ≤ (radius N * 2) ^ a),fun n hn g hg p hp ht => ?_⟩
  obtain ⟨i,hi,hb,hc⟩ := dyadic_index N n hn
  have hh := hN i hi g (Set.pow_subset_pow (subset_insert _ _) (mem_insert _ _) hb hg) p hp ht
  have hd := Real.rpow_le_rpow (radius_pos i).le hc ha
  rw [Real.mul_rpow (by positivity) (by positivity)] at hd
  refine hh.trans ((mul_le_mul_of_nonneg_left hd (hJ.nonneg p)).trans ?_)
  rw [← mul_assoc,mul_comm (J p)]

end QINilpotent.PaperI.Scaling
