module

public import QINilpotent.PaperI.ThresholdContact.Realisation
public import QINilpotent.PaperI.ThresholdContact.Stable

/-! Every finite cut limit is a central shear. A universal walk realises all of them and forces the least ideal to be the entire algebra. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
namespace Contact
open Cuts Mark Examples.Heis
open scoped RealInnerProductSpace

theorem evaluate {q : ℕ → V →ₗ[ℝ] ℝ} {r : V →ₗ[ℝ] ℝ}
    (conv : Tendsto (fun n => (q n).toContinuousLinearMap) atTop (𝓝 r.toContinuousLinearMap))
    (v : V) : Tendsto (fun n => q n v) atTop (𝓝 (r v)) :=
  (ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.tendsto.comp conv

theorem subsequential_iff {q : ℕ → V →ₗ[ℝ] ℝ} (all : Every q)
    (z : Tendsto (fun n => q n Z) atTop (𝓝 1)) (r : V →ₗ[ℝ] ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => (q (φ n)).toContinuousLinearMap)
      atTop (𝓝 r.toContinuousLinearMap)) ↔ ∃ l, r = shear l := by
  constructor
  · rintro ⟨φ,hφ,t⟩
    have hz : r Z = 1 := tendsto_nhds_unique (evaluate (q := q ∘ φ) t Z)
      (z.comp hφ.tendsto_atTop)
    refine ⟨r.comp (LinearMap.inl ℝ Plane ℝ),LinearMap.ext fun v => ?_⟩
    have he : v = v.2 • Z + (v.1,0) := by ext <;> simp [Z]
    conv_lhs => rw [he,map_add,map_smul,hz,smul_eq_mul,mul_one]
    rfl
  rintro ⟨l,rfl⟩
  exact all l

open Scaling

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Cocycle μ H e} {S : Action H (Hilbert μ)}
    {θ : V →ₗ[ℝ] Values V (Hilbert μ)} (h : F.Marked e S θ)
variable (identity : ∀ a : V, O.p (Mark.mean μ (θ a)) = O.p a)
    {P : ℕ → Space S} (common : Common e P)
    {z : ℕ → Values Plane (Hilbert μ)}
    (hz : ∀ j, Plain e (P j) ((initial e S e θ).original O) (z j))

include common hz

theorem of_every (all : Every ((initial e S e θ).qseq O z)) : Different S θ := by
  let q := (initial e S e θ).qseq O z
  obtain ⟨φ,hφ,t⟩ := all (LinearMap.fst ℝ ℝ ℝ)
  obtain ⟨ψ,hψ,u⟩ := all 0
  apply of_subsequences common hz X hφ.tendsto_atTop hψ.tendsto_atTop _
    (evaluate (q := q ∘ φ) t X) (evaluate (q := q ∘ ψ) u X)
  simp [shear_apply,X]

include h identity

theorem all_shears {a : ℕ → ℝ} {d : ℕ → Bool × Bool}
    (visits : Walk.Visits a d) {c : ℝ} (hc : c ≠ 0) {b : Plane}
    {J : ℕ → ℕ} (hj : Tendsto J atTop atTop)
    (conv : Tendsto (fun n => horizontal ((initial e S e θ).qseq O z (J n)) -
      c • Walk.walk a d n) atTop (𝓝 b)) :
    Every ((initial e S e θ).qseq O z) ∧ Different S θ ∧ F.Least e S ⊤ := by
  have all := every_of_walk visits hc hj conv (centre h identity common hz)
  have bad := of_every common hz all
  exact ⟨all,bad,least h bad⟩

end Contact

end Threshold

end QINilpotent.PaperI
