module

public import QINilpotent.Common.PairChart

/-! A Lie ideal gives exactly the same congruence in logarithmic
coordinates as in the group. -/
@[expose] public section
namespace QINilpotent
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {N : Submodule ℝ L} {c : ℕ}

def ExpChart.matches (e : ExpChart G L) (S : Subgroup G) (N : Submodule ℝ L) : Prop :=
  ∀ x : L, e.exp x ∈ S ↔ x ∈ N

variable {S : Subgroup G}

omit [IsTopologicalGroup G] in
theorem ExpChart.matches.log (h : e.matches S N) (g : G) : e.exp.symm g ∈ N ↔ g ∈ S := by
  rw [← h,e.exp.apply_symm_apply]

namespace CentralFiltration
variable [FiniteDimensional ℝ L] (C : CentralFiltration e c)

include C in
theorem product_congr (h : e.ideal N) {x y a b : L} (h₁ : x-y ∈ N) (h₂ : a-b ∈ N) :
    e.product (x,a) - e.product (y,b) ∈ N := by
  let R := N.comap (LinearMap.fst ℝ L L - LinearMap.snd ℝ L L)
  have stab : (C.pairChart C).closedUnder R := by
    rintro ⟨u,v⟩ hu ⟨s,t⟩ hs
    rw [pair_ad]
    change e.ad u s - e.ad v t ∈ N
    have le := N.sub_mem (h u (show s-t ∈ N from hs)) (h t (show u-v ∈ N from hu))
    rw [map_sub,map_sub,ExpChart.ad_skew C.smooth t u,ExpChart.ad_skew C.smooth t v] at le
    convert le using 1
    abel
  exact (C.pair C).product_mem stab (x := (x,y)) (y := (a,b)) h₁ h₂

include C in
theorem relative_mem (h : e.ideal N) (x y : L) : e.relative x y ∈ N ↔ y-x ∈ N := by
  constructor
  · intro hm
    have a : e.relative x y - 0 ∈ N := by rwa [sub_zero]
    have eq := C.product_congr h (show x-x ∈ N by simp) a
    simpa [ExpChart.relative,ExpChart.product,e.zero] using eq
  · intro hm
    have eq := C.product_congr h (show -x - -x ∈ N by simp) hm
    have rel (z : L) : e.product (-x,z) = e.relative x z := by
      simp only [ExpChart.relative,ExpChart.product,e.neg]
    rwa [rel,rel,e.relative_self,sub_zero] at eq

include C in
theorem exp_quotient_eq (h : e.ideal N) (m : e.matches S N) (x y : L) :
    (e.exp x : G ⧸ S) = e.exp y ↔ N.mkQ x = N.mkQ y := by
  rw [QuotientGroup.eq,← m.log]
  change e.relative x y ∈ N ↔ Submodule.Quotient.mk x = Submodule.Quotient.mk y
  rw [C.relative_mem h,Submodule.Quotient.eq,← Submodule.neg_mem_iff N,neg_sub]

end CentralFiltration
end QINilpotent
