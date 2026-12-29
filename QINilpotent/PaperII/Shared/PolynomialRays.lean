module

public import QINilpotent.PaperII.Shared.Lifting

/-! Paper II §2, end of red:minimal. Only polynomiality on individual
dilation rays is needed for the growth argument. The coefficients are
vectors, and the degree need not be uniform in the base point. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Measure NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem bounded_polynomial (n : ℕ) (c : ℕ → V) (C : ℝ)
    (bd : ∀ r : ℝ, 1 ≤ r → ‖∑ i ∈ Finset.range n, (r^i) • c i‖ ≤ C) :
    ∃ a : V, ∀ r : ℝ, ∑ i ∈ Finset.range n, (r^i) • c i = a := by
  induction n generalizing c C with
  | zero => exact ⟨0,fun r => by simp⟩
  | succ n ih =>
    let f := fun r : ℝ => ∑ i ∈ Finset.range n, (r^i) • c (i+1)
    have split (r : ℝ) :
        ∑ i ∈ Finset.range (n+1), (r^i) • c i = r • f r + c 0 := by
      rw [Finset.sum_range_succ']
      simp only [f,Finset.smul_sum,smul_smul,pow_succ',pow_zero,one_smul]
    have estimate (r : ℝ) (hr : 1 ≤ r) : r * ‖f r‖ ≤ C + ‖c 0‖ := by
      have h := bd r hr
      rw [split] at h
      have a := (norm_sub_le (r • f r + c 0) (c 0)).trans (add_le_add_left h _)
      rwa [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg (zero_le_one.trans hr)] at a
    obtain ⟨a,ha⟩ := ih (fun i => c (i+1)) (C + ‖c 0‖)
      (fun r hr => (le_mul_of_one_le_left (norm_nonneg _) hr).trans (estimate r hr))
    have same : ∀ r, f r = a := ha
    have zero : a = 0 := by
      by_contra ne
      obtain ⟨r,hr⟩ := exists_gt (max 1 ((C + ‖c 0‖) / ‖a‖))
      have h := estimate r ((le_max_left _ _).trans hr.le)
      rw [same] at h
      exact h.not_gt ((div_lt_iff₀ (norm_pos_iff.mpr ne)).mp ((le_max_right _ _).trans_lt hr))
    exact ⟨c 0,fun r => by rw [split,same,zero,smul_zero,zero_add]⟩

variable {G : Type*} [Group G] [MetricSpace G] {D : Dilations G}

/-- A polynomial on each ray, with constant term the value at the identity. -/
def polynomialRays (D : Dilations G) (f : G → V) : Prop :=
  ∀ x, ∃ (n : ℕ) (c : ℕ → V), ∀ r : ℝ, 0 < r →
    f (D.δ r x) - f 1 = ∑ i ∈ Finset.range n, (r^(i+1)) • c i

variable {K J : ℝ≥0}

theorem polynomialRays.linear {f : G → V} (h : polynomialRays D f)
    (hf : LipschitzWith K f) (one : f 1 = 0) (unit : ∀ y, D.δ 1 y = y) (x : G) (r : ℝ) (hr : 0 < r) :
    f (D.δ r x) = r • f x := by
  obtain ⟨n,c,hc⟩ := h x
  have eq (s : ℝ) (hs : 0 < s) : f (D.δ s x) = s • ∑ i ∈ Finset.range n, (s^i) • c i := by
    simpa only [one,sub_zero,Finset.smul_sum,smul_smul,pow_succ'] using hc s hs
  obtain ⟨a,ha⟩ := bounded_polynomial n c (K * dist x 1) (by
    intro s hs
    have hp := zero_lt_one.trans_le hs
    have b := hf.dist_le_mul (D.δ s x) (D.δ s 1)
    rw [D.scale hp,map_one,one,dist_zero_right,eq s hp,norm_smul,Real.norm_of_nonneg hp.le,
      mul_left_comm (K : ℝ)] at b
    exact (mul_le_mul_iff_right₀ hp).mp b)
  have e := eq 1 one_pos
  rw [ha,one_smul] at e
  rw [eq r hr,ha,← e,unit]

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {P : Horizontal e D V}
    [IsIsometricSMul G G] [LocallyCompactSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {μ : Measure G} [IsHaarMeasure μ] {B : G ≃ G} [FiniteDimensional ℝ V]

theorem identity_of_polynomial (T : Triangular e) (hf : LipschitzWith K B)
    (hi : LipschitzWith J B.symm) (one : B 1 = 1) (gen : generates P)
    (ha : ∀ᵐ x ∂μ, ∃ a, blockAt P B x a) (id : blockAt P B 1 LinearMap.id)
    (poly : polynomialRays D (fun x => P.p (B x) - P.p x)) : ∀ x, B x = x := by
  obtain ⟨A,lim,_,lift⟩ := id
  have fix : ∀ y, A y = y := gen.unique (map_one A) (by
    intro v x
    rw [map_mul,lift,LinearMap.id_apply])
  obtain ⟨_,lip⟩ := P.proj_lip
  have unit : ∀ y, D.δ 1 y = y := gen.unique (map_one _) (by
    intro v x
    rw [map_mul,Horizontal.lift,P.dilate one_pos,one_smul])
  have linear := poly.linear ((lip.comp hf).sub lip) (by simp [one]) unit
  apply unique_lift T hf hi one gen ha
  intro y
  have ic (u : G) : increment B 1 u = B u := by simp [increment,one]
  have h := identify_increment (k := 1) lim P.cont
    (fun r hr x => by rw [pow_one,P.scale hr]) y (by
      intro r hr
      have eq := linear y r hr
      rw [P.scale hr,smul_sub] at eq
      rw [ic,ic,pow_one]
      exact sub_left_inj.mp eq)
  rwa [ic,fix] at h

end QINilpotent.PaperII
