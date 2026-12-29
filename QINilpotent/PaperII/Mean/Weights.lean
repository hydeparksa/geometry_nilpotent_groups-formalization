module

public import QINilpotent.PaperII.Mean.Regularity

/-! A pullback coefficient is a function of the point, its image and
the full left differential. Input weight a and output weight b give
the exact factor r^b / r^a. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak
open scoped ContDiff

variable {G L V Z : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    (φ : Mollifier e μ) (H : Stratified e D i c) {F : G → G} {r s : ℝ}
    {P : G × G × (L →L[ℝ] L) → Z} {a b : ℕ}

def pullbackWeight (e : ExpChart G L) (D : Dilations G) (a b : ℕ)
    (P : G × G × (L →L[ℝ] L) → Z) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ A T : L →L[ℝ] L,
    (∀ v, D.linear e r (T v) = A (D.linear e r v)) →
    ∀ x y, r^a • P (x,y,A) = r^b • P (x,y,T)

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] in
theorem pullbackWeight.rescale (h : pullbackWeight e D a b P) (hr : 0 < r)
    {A T : L →L[ℝ] L} (ht : ∀ v, D.linear e r (T v) = A (D.linear e r v)) (x y : G) :
    P (x,y,A) = (r^b / r^a) • P (x,y,T) := by
  rw [div_eq_inv_mul,← smul_smul,eq_inv_smul_iff₀ (pow_ne_zero _ hr.ne')]
  exact h r hr A T ht x y

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] in
theorem pullbackWeight.zero (h : pullbackWeight e D a b P) (ne : a ≠ b)
    {A : L →L[ℝ] L} (ht : ∀ v, D.linear e 2 (A v) = A (D.linear e 2 v)) (x y : G) :
    P (x,y,A) = 0 := by
  have eq := h 2 (by norm_num) A A ht x y
  have hn := (pow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective.ne ne
  exact (smul_eq_zero.mp (show ((2 : ℝ)^a-2^b) • P (x,y,A) = 0 by
    rw [sub_smul,eq,sub_self])).resolve_left (sub_ne_zero.mpr hn)

noncomputable def smoothValue (e : ExpChart G L) (P : G × G × (L →L[ℝ] L) → Z)
    (F : G → G) (x : G) := P (x,F x,jacobian e F x)

noncomputable def gradedValue (e : ExpChart G L) (D : Dilations G)
    (P : G × G × (L →L[ℝ] L) → Z) (F : G → G) (x : G) := P (x,F x,pansu e D F x)

namespace Mollifier

theorem smoothValue_eq (hp : pullbackWeight e D a b P) (hf : Continuous F)
    (hr : 0 < r) (x : G) :
    smoothValue e P (φ.mean H F r) x =
      (r^b / r^a) • P (x,φ.mean H F r x,φ.normalSpace H F r x) :=
  hp.rescale hr (φ.normal_space H hf hr x) x _

variable [LocallyCompactSpace G] [IsIsometricSMul G G]

theorem weighted_bound (hp : pullbackWeight e D a b P)
    (cp : ∀ K, IsCompact K → ∃ C : ℝ, ∀ z ∈ K, ‖P z‖ ≤ C)
    (hf : LocallyLipschitz F) {S : Set G} (hs : IsCompact S) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ S, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ‖smoothValue e P (φ.mean H F r) x‖ ≤ r^b / r^a * B := by
  obtain ⟨R,_,bd⟩ := φ.normal_bound H hf hs
  obtain ⟨U,hu,_,im⟩ := φ.compact_image H hf hs
  obtain ⟨B,hB⟩ := cp _ (hs.prod (hu.prod (isCompact_closedBall (0 : L →L[ℝ] L) R)))
  refine ⟨max 1 B,lt_of_lt_of_le one_pos (le_max_left _ _),fun x hx r hr le => ?_⟩
  rw [φ.smoothValue_eq H hp hf.continuous hr,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((hB _ ⟨hx,im r hr le hx,mem_closedBall.mpr
    (by rw [dist_zero_right]; exact (bd x hx r hr le).1)⟩).trans (le_max_right _ _)) (by positivity)

theorem weighted_limit (hp : pullbackWeight e D a b P) (hle : a ≤ b) (cp : Continuous P)
    (hf : LocallyLipschitz F) {x : G} (h : pansuAt D F x) :
    Tendsto (fun r => smoothValue e P (φ.mean H F r) x) (𝓝[>] 0) (𝓝 (gradedValue e D P F x)) := by
  have values := (cp.tendsto (x,F x,pansu e D F x)).comp
    (tendsto_const_nhds.prodMk_nhds ((φ.pointwise H hf x).prodMk_nhds (φ.normal_pansu H hf h)))
  have pow := (tendsto_id.mono_right nhdsWithin_le_nhds :
    Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).pow (b-a)
  have he : (0 : ℝ)^(b-a) • P (x,F x,pansu e D F x) = gradedValue e D P F x := by
    unfold gradedValue
    rcases hle.eq_or_lt with rfl | lt
    · simp
    · rw [zero_pow (Nat.sub_pos_of_lt lt).ne',zero_smul,hp.zero lt.ne
        (fun v => (H.pansu_graded hf x (r := 2) (by norm_num) v).symm)]
  have t := pow.smul values
  rw [he] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have pos : 0 < r := hr
  rw [φ.smoothValue_eq H hp hf.continuous pos,id_eq,pow_sub₀ r pos.ne' hle,div_eq_mul_inv]
  rfl

end Mollifier
end QINilpotent.PaperII
