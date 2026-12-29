module

public import QINilpotent.PaperII.Bigrading.Profile

/-! Choose the last surviving first-row word. No assumption on the
multiplicities of the two-letter relations is needed. -/
@[expose] public section
namespace QINilpotent.PaperII.Bigrading
open Module Set Parity
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (law : ContDiff ℝ ∞ e.product) {x y : L} {z : L}
    {a b : ℤ} {p q : Parity.Degree} {m n : ℕ}
    [FiniteDimensional ℝ L] {P : Multiset Parity.Degree}

include law

theorem Profile.edge (h : Profile e x y P) (s : ∀ i j, P.count (i,j) = P.count (j,i))
    (nz : e.ad x (e.ad x y) ≠ 0) : ∃ m, Edge P m := by
  have two : (2,1) ∈ P := (h.first law (n := 2)).mpr nz
  let W := P.toFinset.filter (fun p => p.2 = 1)
  have mem : ∀ a : ℤ, (a,1) ∈ W ↔ (a,1) ∈ P := by simp [W]
  obtain ⟨⟨a,b⟩,q,max⟩ := W.exists_max_image Prod.fst ⟨_,(mem 2).mpr two⟩
  have m : b = 1 := (Finset.mem_filter.mp q).2
  subst b
  have lower : (2:ℤ) ≤ a := max _ ((mem 2).mpr two)
  have qa : (↑a.toNat,1) ∈ P := by rw [Int.toNat_of_nonneg (by omega)]; exact (mem a).mp q
  refine ⟨a.toNat,h.positive,by omega,s,?_,?_⟩
  · intro j
    rw [h.count,axis law]
    have hn : x ≠ 0 := fun u => nz (by simp [u])
    by_cases hj : j = 1
    · subst j
      exact finrank_span_singleton (K := ℝ) hn
    · simp [hj]
  intro j
  split
  · have eq : (j.toNat:ℤ) = j := by omega
    rw [h.count,← eq,first_row law]
    exact finrank_span_singleton (K := ℝ) (persists ((h.first law).mp qa) (by omega))
  · apply Multiset.count_eq_zero.mpr
    intro w
    have pos : 0 ≤ j := (h.positive _ w).1
    have le : j ≤ a := max _ ((mem j).mpr w)
    omega

end QINilpotent.PaperII.Bigrading
