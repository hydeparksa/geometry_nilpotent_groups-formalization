module

public import QINilpotent.PaperI.FlagLimit.Choose

/-! A single adapted frame carries both the strict parameter and the limiting rational exponents. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {ι : Type*} {t : Triple V Z}

structure Frame (t : Triple V Z) (ι : Type*) where
  θ : ℝ
  d : Asymmetric t θ
  inv : ∀ g, Symmetry t g → ∀ x, d.b.val (g x) = d.b.val x
  e : Basis ι ℝ V
  fits : Adapted e d.b.val
  q : ι → ℚ
  pattern : Retains θ (fun i => d.b.val (e i)) (fun i => (q i : ℝ))

theorem frame [FiniteDimensional ℝ V] (t : Triple V Z) :
    Nonempty (Frame t (Fin (finrank ℝ V))) := by
  let θ := fun n : ℕ => 1 - (1 / ((n : ℝ) + 1)) / 2
  have pos (n : ℕ) : 0 < θ n := by
    have d : 1 / ((n : ℝ) + 1) ≤ 1 := one_div_le_one_div_of_le zero_lt_one
      (by simp : (1 : ℝ) ≤ n + 1) |>.trans (by norm_num)
    unfold θ
    linarith
  have lt (n : ℕ) : θ n < 1 := sub_lt_self _ (by positivity)
  have lim : Tendsto θ atTop (𝓝 1) := by
    have a : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [θ] using (tendsto_const_nhds (x := (1 : ℝ))).sub (a.div_const 2)
  choose d h using fun n => asymmetric t (pos n) (lt n)
  choose e he using fun n => adapted_exists (d n).b.finite
  obtain ⟨n,q,p⟩ := choose_exponents (a := fun n i => (d n).b.val (e n i)) lim
    (fun n i => ⟨((d n).positive _).le,(d n).b.top _⟩)
  exact ⟨⟨θ n,d n,h n,e n,he n,q,p⟩⟩

namespace Asymmetric
variable {θ : ℝ} (d : Asymmetric t θ)

theorem top_iff {x : V} : d.b.val x = 1 ↔ x ∈ t.first := by
  rw [t.mem_first]
  constructor
  · intro h y z
    by_contra n
    have a := d.upper n
    rw [h] at a
    linarith [mul_pos d.pos (add_pos (d.positive y) (d.positive z))]
  · intro h
    by_contra n
    obtain ⟨y,z,k,_⟩ := d.detect x (lt_of_le_of_ne (d.b.top _) n)
    exact k (h y z)

end Asymmetric

end QINilpotent.PaperI.Flag
