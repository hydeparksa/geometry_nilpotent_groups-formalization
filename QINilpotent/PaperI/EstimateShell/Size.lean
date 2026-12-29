module

public import QINilpotent.PaperI.EstimateShell.Bounds

/-! All normalised shell pieces are tested in the same compact set. A
single fixed Schwartz seminorm controls the cost of the pieces. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L]
namespace GradedScale
variable (A : GradedScale e) {q : ℝ} (hq : 1 < q)

noncomputable def window (A : GradedScale e) {q : ℝ} (hq : 1 < q) :=
  tsupport (value (core e)) ∪ tsupport (value (A.shell hq))

theorem compact_window : IsCompact (A.window hq) :=
  (value_compact _).isCompact.union (value_compact _).isCompact

theorem piece_supported (j : ℕ) (f : 𝓢(L, ℝ)) :
    Supported (tsupport (value (if j = 0 then core e else A.shell hq))) (A.piece hq j f) :=
  (show Supported _ (if j = 0 then core e else A.shell hq) from
    Subset.rfl).times (A.push (inv_pos.mpr (pow_pos (zero_lt_one.trans hq) j)) f).smooth'

theorem piece_window (j : ℕ) (f : 𝓢(L, ℝ)) : Supported (A.window hq) (A.piece hq j f) := by
  apply (piece_supported A hq j f).mono
  unfold window
  split
  · exact subset_union_left
  · exact subset_union_right

theorem piece_size (b : ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ∀ {f : 𝓢(L, ℝ)} {B : ℝ}, 0 < B → JetBound m B f →
      ∀ j, SmallTest b (C*B) (A.piece hq j f) := by
  obtain ⟨m,D,hD,h⟩ := A.shell_jet hq b
  obtain ⟨E,hE,g⟩ := exists_smallTest (core e) b
  obtain ⟨F,hF,k⟩ := exists_smallTest (A.shell hq) b
  refine ⟨m,2^b * D * max E F,by positivity,fun {f B} hB H j =>
    SmallTest.of_support (A.piece_supported hq j f) (by positivity) ?_⟩
  let ψ := if j = 0 then core e else A.shell hq
  have hψ : SmallTest b (max E F) ψ := by
    unfold ψ
    split
    · exact g.mono le_rfl (le_max_left _ _)
    · exact k.mono le_rfl (le_max_right _ _)
  let t (x : L) := (q^j)^A.dim * f (A.act (q^j) x)
  have st : ContDiff ℝ ∞ t := contDiff_const.mul (f.smooth'.comp (A.act _).contDiff)
  intro n hn x hx
  rw [funext (A.piece_apply hq j f)]
  apply (norm_iteratedFDeriv_mul_le st (value_smooth ψ) x (by simp : (n : ℕ∞ω) ≤ ∞)).trans
  rw [mul_right_comm _ (max E F),mul_assoc (2^b)]
  apply leibniz_bound hn (f := fun i => ‖iteratedFDeriv ℝ i t x‖)
    (g := fun i => ‖iteratedFDeriv ℝ i (value ψ) x‖)
  · exact fun i hi => ⟨norm_nonneg _,h H j x hx i (hi.trans hn)⟩
  · exact fun i hi => ⟨norm_nonneg _,hψ i (hi.trans hn) x⟩

end GradedScale

end QINilpotent.PaperI.Estimates
