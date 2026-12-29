module

public import QINilpotent.PaperI.ExampleTwist.Plane

/-! A locally finite family of disjoint open annuli. Every point has a neighbourhood meeting at most one closed support. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Twist
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane area)
open Real Metric

noncomputable def R (n : ℕ) := (4:ℝ)^n
noncomputable def size (n : ℕ) (v : Plane) := ρ ((R n)⁻¹ • v)
def band (n : ℕ) := {v : Plane | size n v ∈ Ioo (1:ℝ) 9}
def core (n : ℕ) := {v : Plane | size n v ∈ Icc (2:ℝ) 6}

theorem R_one (n : ℕ) : 1 ≤ R n := one_le_pow₀ (by norm_num)
theorem R_pos (n : ℕ) : 0 < R n := zero_lt_one.trans_le (R_one n)

@[fun_prop] theorem continuous_size (n : ℕ) : Continuous (size n) :=
  by unfold size; fun_prop

theorem size_eq (n : ℕ) (v : Plane) : size n v = ρ v / (16:ℝ)^n := by
  rw [show (16:ℝ) = 4^2 by norm_num,← pow_mul,Nat.mul_comm,pow_mul]
  simp [size,ρ,R,div_eq_inv_mul,mul_pow,← inv_pow,mul_add]

theorem band_open (n : ℕ) : IsOpen (band n) := isOpen_Ioo.preimage (continuous_size n)
theorem core_closed (n : ℕ) : IsClosed (core n) := isClosed_Icc.preimage (continuous_size n)
theorem core_band (n : ℕ) : core n ⊆ band n := fun _ h =>
  ⟨(by norm_num : (1:ℝ)<2).trans_le h.1,h.2.trans_lt (by norm_num : (6:ℝ)<9)⟩

theorem band_unique {m n : ℕ} {v : Plane} (hm : v ∈ band m) (hn : v ∈ band n) : m = n := by
  have aux {a b : ℕ} (ha : v ∈ band a) (hb : v ∈ band b) : b ≤ a := by
    by_contra! h
    have le : (16:ℝ)^(a+1) ≤ 16^b := pow_le_pow_right₀ (by norm_num) h
    rw [pow_succ] at le
    have hx := ha.2
    have hy := hb.1
    rw [size_eq,div_lt_iff₀ (by positivity)] at hx
    rw [size_eq,lt_div_iff₀ (by positivity)] at hy
    linarith [show (0:ℝ)<16^a by positivity]
  exact le_antisymm (aux hn hm) (aux hm hn)

theorem finite : LocallyFinite core := by
  intro v
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (ρ v) (by norm_num : (1:ℝ)<16)
  refine ⟨{w | ρ w < 16^N},continuous_ρ.continuousAt.eventually (gt_mem_nhds hN),?_⟩
  apply (Set.finite_Iio N).subset
  rintro n ⟨w,hw,hv⟩
  have h := (core_band n hw).1
  rw [size_eq,lt_div_iff₀ (by positivity),one_mul] at h
  exact lt_of_not_ge (fun hn => (h.trans hv).not_ge (pow_le_pow_right₀ (by norm_num) hn))

end QINilpotent.PaperI.Examples.Twist
