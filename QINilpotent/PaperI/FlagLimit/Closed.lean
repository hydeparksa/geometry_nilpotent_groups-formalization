module

public import QINilpotent.PaperI.FlagLimit.Rational

/-! Choose a late frame for which every weak comparison and every attained equality survives in the limit. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology

variable {ι : Type*}

structure Retains (θ : ℝ) (a w : ι → ℝ) : Prop where
  bound : ∀ i, w i ∈ Icc (0 : ℝ) 1
  one : ∀ i, a i = 1 → w i = 1
  order : ∀ i j, a i ≤ a j → w i ≤ w j
  upper : ∀ i j k, a i + θ * (a j + a k) ≤ 1 → w i + w j + w k ≤ 1
  keep : ∀ i j k, a i + θ * (a j + a k) = 1 → w i + w j + w k = 1

theorem late_le {u v : ℕ → ℝ} {a b : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) :
    ∀ᶠ n in atTop, u n ≤ v n → a ≤ b := by
  by_cases h : a ≤ b
  · exact Eventually.of_forall fun _ _ => h
  · exact (hv.eventually_lt hu (lt_of_not_ge h)).mono fun _ d e => False.elim (d.not_ge e)

theorem late_eq {u : ℕ → ℝ} {a : ℝ} (hu : Tendsto u atTop (𝓝 a)) :
    ∀ᶠ n in atTop, u n = 1 → a = 1 := by
  by_cases h : a = 1
  · exact Eventually.of_forall fun _ _ => h
  · exact (hu.eventually_ne h).mono fun _ d e => False.elim (d e)

theorem closed_patterns [Finite ι] {θ : ℕ → ℝ} {a : ℕ → ι → ℝ} {w : ι → ℝ}
    (t : Tendsto θ atTop (𝓝 1)) (h : Tendsto a atTop (𝓝 w))
    (b : ∀ i, w i ∈ Icc (0 : ℝ) 1) : ∀ᶠ n in atTop, Retains (θ n) (a n) w := by
  have v := tendsto_pi_nhds.mp h
  have sum (i j k : ι) : Tendsto
      (fun n => a n i + θ n * (a n j + a n k)) atTop (𝓝 (w i + w j + w k)) := by
    simpa [add_assoc] using (v i).add (t.mul ((v j).add (v k)))
  have o := eventually_all.mpr fun i => late_eq (v i)
  have q := eventually_all.mpr fun i => eventually_all.mpr fun j => late_le (v i) (v j)
  have u := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun k => late_le (sum i j k) (tendsto_const_nhds (x := (1 : ℝ)))
  have e := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun k => late_eq (sum i j k)
  filter_upwards [o,q,u,e] with n i j k l
  exact ⟨b,i,j,k,l⟩

end QINilpotent.PaperI.Flag
