module

public import QINilpotent.PaperII.Character.Trace

/-! Parameters of the tests in red:two. Write the unequal degrees as
(v + 2q, v). The exceptional parity forces the smaller degree to be
one and the diagonal exponent to be three. -/
@[expose] public section
namespace QINilpotent.PaperII.Two
open Module Set Bigrading Character
open scoped ContDiff



structure Exponents where
  d : ℕ
  k : ℕ
  v : ℕ
  q : ℕ
  pos : 0 < k
  lt : k < d
  step : 0 < q
  parity : Even v ∨ (k = 3 ∧ v = 1)

namespace Exponents

def u (r : Exponents) := r.v + 2*r.q
def mean (r : Exponents) := r.v + r.q

noncomputable def sign (r : Exponents) (ε : ℝ) : ℝ := if Even r.v then 1 else ε

noncomputable def pair (r : Exponents) (s t : ℝ) :=
  (s*t)^r.v * ((s^r.q)^2 + (t^r.q)^2)

theorem power_pair (r : Exponents) (s t : ℝ) :
    pairPower (r.u,r.v) s t = r.pair s t := by
  simp only [pairPower,power,Prod.swap_prod_mk,zpow_natCast,u,pair,pow_add,mul_pow,
    show 2*r.q = r.q*2 from mul_comm _ _,pow_mul]
  ring

theorem power_same (r : Exponents) (s t : ℝ) :
    power s t (r.k,r.k) = (s*t)^r.k := by simp [power,mul_pow]

end Exponents

theorem exponents {P : Multiset Parity.Degree} (h : Parity.Positive P)
    (w : Parity.Witnesses P) : ∃ r : Exponents, P.sum.1 = r.d ∧
      Parity.coeff P r.k r.k ≠ 0 ∧ Parity.coeff P r.u r.v ≠ 0 := by
  obtain ⟨k,u,v,hk,lk,a,l,b,s⟩ := w
  have hv := (h.bounds b).2.1
  let q := ((u-v)/2).toNat
  have ev : (u-v) % 2 = 0 := by
    rcases s with ⟨g,f⟩|⟨_,rfl,rfl⟩
    · rw [Int.even_iff] at g f
      omega
    decide
  have e : v.toNat + 2*q = u.toNat := by unfold q; omega
  have d : Even v.toNat ∨ (k.toNat = 3 ∧ v.toNat = 1) := by
    rcases s with ⟨_,g⟩|⟨rfl,_,rfl⟩
    · rw [Int.even_iff] at g
      exact .inl (Nat.even_iff.mpr (by omega))
    exact .inr ⟨rfl,rfl⟩
  refine ⟨⟨P.sum.1.toNat,k.toNat,v.toNat,q,by omega,by omega,by omega,d⟩,by simp; omega,?_,?_⟩
  · simpa only [Int.toNat_of_nonneg hk.le] using a
  change Parity.coeff P (↑(v.toNat + 2*q)) v.toNat ≠ 0
  rwa [e,Int.toNat_of_nonneg (hv.trans l.le),Int.toNat_of_nonneg hv]

end QINilpotent.PaperII.Two
