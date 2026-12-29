module

public import QINilpotent.PaperI.BallCoordinates.Indices

/-! A vanishing scaled logarithm has sublinear word length. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable [FiniteDimensional ℝ L]
variable {B : Set G}
variable {I : Type*} {l : Filter I} {n : I → ℕ} {u : I → G}

def Negligible (l : Filter I) (n : I → ℕ) (B : Set G) (u : I → G) :=
  ∀ k : ℕ, ∀ᶠ i in l, u i ∈ B^(2^(n i-k))

theorem negligible (hb : B ∈ 𝓝 (1 : G)) (hn : Tendsto n l atTop)
    (hu : Tendsto (fun i => P.normal (n i) (u i)) l (𝓝 0)) :
    Negligible l n B u := by
  obtain ⟨d,hd⟩ := P.short hb 0
  obtain ⟨j,hj⟩ := large_power d
  intro k
  have t := (index_sub hn (k+j)).prodMk (P.tendsto_sub hn hu (k+j))
  filter_upwards [t.eventually hd,hn.eventually (eventually_ge_atTop (k+j))] with i hi ei
  change P.atScale (n i-(k+j)) (P.normal (n i-(k+j)) (u i)) ∈ B^(d*2^(n i-(k+j))) at hi
  rw [P.atScale_normal] at hi
  have le : d*2^(n i-(k+j)) ≤ 2^(n i-k) := by
    refine (Nat.mul_le_mul_right _ hj).trans ?_
    rw [← pow_add,show j+(n i-(k+j)) = n i-k by omega]
  exact Set.pow_subset_pow_right (mem_of_mem_nhds hb) le hi

theorem shrink {K : Set L} (hK : IsCompact K) {U : Set L} (hU : U ∈ 𝓝 (0 : L)) :
    ∀ᶠ k in atTop, ∀ x ∈ K, P.dil (dy k) x ∈ U := by
  apply compact_eventually hK
  intro x _
  have f : PolynomialMap (fun p : ℝ × L => P.dil p.1 p.2) :=
    P.poly_dil (.linear (LinearMap.fst ℝ ℝ L)) (.linear (LinearMap.snd ℝ ℝ L))
  have a : Tendsto (fun z : ℕ × L => (dy z.1,z.2)) (atTop ×ˢ 𝓝 x) (𝓝 (0,x)) :=
    (dy_small.comp tendsto_fst).prodMk_nhds tendsto_snd
  have h := (f.continuous.tendsto (0,x)).comp a
  rw [P.dil_zero] at h
  exact h hU

end Split

end QINilpotent.PaperI.Scaling
