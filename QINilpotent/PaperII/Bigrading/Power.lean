module

public import QINilpotent.PaperII.Bigrading.Words

/-! The single dilation with factors two and three separates all letter counts.
We use integral exponents so that addition of degrees also works on differences. -/
@[expose] public section
namespace QINilpotent.PaperII.Bigrading
open Module Set Parity
open scoped ContDiff

variable {p q : Parity.Degree} {s t : ℝ}

noncomputable def power (s t : ℝ) (p : Parity.Degree) : ℝ := s ^ p.1 * t ^ p.2

theorem power_add (hs : s ≠ 0) (ht : t ≠ 0) (p q : Parity.Degree) :
    power s t (p+q) = power s t p * power s t q := by
  simp only [power, Prod.fst_add, Prod.snd_add, zpow_add₀ hs, zpow_add₀ ht]
  ring

theorem power_nat (hp : 0 ≤ p.1) (hq : 0 ≤ p.2) (s t : ℝ) :
    power s t p = s ^ p.1.toNat * t ^ p.2.toNat := by
  rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg hp, Int.toNat_of_nonneg hq]
  rfl

noncomputable def code : Parity.Degree → ℝ := power 2 3

private theorem two_le {i j k l : ℕ} (h : 2^i*3^j = 2^k*3^l) : k ≤ i := by
  by_contra! hlt
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt hlt
  rw [show i + d + 1 = i + (d+1) by omega,pow_add,mul_assoc] at h
  have t := mul_left_cancel₀ (by positivity : (2:ℕ)^i ≠ 0) h
  have odd : Odd ((3:ℕ)^j) := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow
  apply Nat.not_even_iff_odd.mpr odd
  rw [t]
  exact Nat.even_mul.mpr (.inl (Nat.even_pow.mpr ⟨⟨1,rfl⟩,by omega⟩))

private theorem code_nat (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) (hq : 0 ≤ q.1 ∧ 0 ≤ q.2)
    (h : code p = code q) : p = q := by
  rw [code,power_nat hp.1 hp.2,power_nat hq.1 hq.2] at h
  have nat : 2^p.1.toNat * 3^p.2.toNat = 2^q.1.toNat * 3^q.2.toNat := by exact_mod_cast h
  have a := le_antisymm (two_le nat.symm) (two_le nat)
  rw [a] at nat
  have b := (pow_right_strictMono₀ (show (1:ℕ) < 3 by decide)).injective
    (mul_left_cancel₀ (by positivity : (2:ℕ)^q.1.toNat ≠ 0) nat)
  exact Prod.ext (by omega) (by omega)

theorem code_injective : Function.Injective code := by
  intro p q eq
  let r : Parity.Degree := (-min p.1 q.1, -min p.2 q.2)
  apply add_right_cancel (b := r)
  apply code_nat <;> try simp only [Prod.fst_add, Prod.snd_add, r]; constructor <;> omega
  unfold code at *
  rw [power_add (by norm_num) (by norm_num),power_add (by norm_num) (by norm_num) q,eq]

end QINilpotent.PaperII.Bigrading
