module

public import QINilpotent.PaperII.Kernel.Rescale

/-! A finite sequence of two-scale differences removes successive
positive homogeneous moments without changing the total mass.
The final difference also annihilates the weight-zero part. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    (ν : Measure L) [IsAddHaarMeasure ν]
    {p : L → ℂ} {n a : ℕ}

noncomputable def massMap : Kernel e →ₗ[ℝ] ℝ where
  toFun := mass ν
  map_add' φ ψ := integral_add ((value_smooth φ).continuous.integrable_of_hasCompactSupport
    (value_compact φ)) ((value_smooth ψ).continuous.integrable_of_hasCompactSupport
    (value_compact ψ))
  map_smul' t φ := integral_smul t (value φ)

include H in
theorem mass_rescale {r : ℝ} (hr : 0 < r) (φ : Kernel e) :
    massMap ν (rescale D hr φ) = massMap ν φ := by
  simpa only [smul_eq_mul,mul_one] using!
    integral_rescale H ν hr φ (fun _ => (1 : ℝ))

include H in
theorem density_rescale (hp : Continuous p) (h : Scales e D a 0 p)
    {r : ℝ} (hr : 0 < r) (φ : Kernel e) :
    density ν hp (rescale D hr φ) = r^a • density ν hp φ := by
  have eq (x : L) : p (D.linear e r x) = r^a • p x := by
    simpa only [pow_zero,one_smul] using h r hr x
  refine (integral_rescale H ν hr φ p).trans ?_
  rw [← show (∫ x, value φ x • p x ∂ν) = density ν hp φ from rfl,← integral_smul]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [eq,smul_comm])

def Cancel (D : Dilations G) (n : ℕ) (φ : Kernel e) : Prop :=
  ∀ a : ℕ, 0 < a → a ≤ n → ∀ p : L → ℂ, ∀ hp : Continuous p, Scales e D a 0 p →
    density ν hp φ = 0

include H in
theorem exists_cancel (n : ℕ) :
    ∃ φ : Kernel e, massMap ν φ = 1 ∧ Cancel ν D n φ := by
  induction n with
  | zero =>
    obtain ⟨φ,_,hφ⟩ := mass_test (e := e) (Ω := univ) (a := 0) ν
      (univ_mem (f := 𝓝 0)) (by simp)
    refine ⟨(mass ν φ)⁻¹ • φ,?_,fun a ha h => False.elim (by omega)⟩
    rw [map_smul]
    exact inv_mul_cancel₀ hφ.ne'
  | succ n ih =>
    obtain ⟨φ,hm,hc⟩ := ih
    let t := (2 : ℝ)^(n+1)
    have ne : t-1 ≠ 0 := sub_ne_zero.mpr
      (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega : n+1 ≠ 0)).ne'
    have two : (0 : ℝ) < 2 := by norm_num
    refine ⟨(t-1)⁻¹ • (t • φ - rescale D two φ),?_,?_⟩
    · rw [map_smul,map_sub,map_smul,mass_rescale H ν two,hm,smul_eq_mul,
        smul_eq_mul,mul_one,inv_mul_cancel₀ ne]
    intro a ha h p hp s
    rw [map_smul,map_sub,map_smul,density_rescale H ν hp s two]
    rcases Nat.eq_or_lt_of_le h with rfl|lt
    · rw [show t = 2^(n+1) from rfl,sub_self,smul_zero]
    · rw [hc _ ha (by omega) p hp s,smul_zero,smul_zero,sub_zero,smul_zero]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem Weighted.continuous (hp : Weighted e D n p) : Continuous p := by
  induction hp with
  | zero => exact continuous_const
  | piece _ h _ => exact h.continuous
  | add _ _ h k => exact h.add k

include H in
theorem Cancel.difference {φ : Kernel e} (h : Cancel ν D n φ) (hp : Weighted e D n p)
    {r : ℝ} (hr : 0 < r) :
    (∫ x, value (φ - rescale D hr φ) x • p x ∂ν) = 0 := by
  induction hp with
  | zero => simp
  | @piece a p le sm s =>
    change density ν sm.continuous (φ - rescale D hr φ) = 0
    rw [map_sub,density_rescale H ν sm.continuous s hr]
    rcases Nat.eq_zero_or_pos a with rfl|ha
    · rw [pow_zero,one_smul,sub_self]
    · rw [h a ha le p sm.continuous s,smul_zero,sub_zero]
  | add hp hq pp qq =>
    simp only [smul_add]
    rw [integral_add (pairing_integrable ν _ hp.continuous)
      (pairing_integrable ν _ hq.continuous),pp,qq,add_zero]

theorem dyadic_difference {ι : Type*} (v : Basis ι ℝ V) (m : ℕ) :
    ∃ φ : Kernel e, massMap ν φ = 1 ∧
      φ - rescale D (by norm_num : (0 : ℝ) < 2) φ ∈
        wordRange (stratifiedLaw H) (fun j => i (v j)) univ m := by
  obtain ⟨φ,hm,hc⟩ := exists_cancel H ν (c*(m-1))
  have con : IsConnected (univ : Set G) := by
    simpa only [image_univ,e.exp.surjective.range_eq] using
      isConnected_univ.image e.exp e.exp.continuous.continuousOn
  exact ⟨φ,hm,decompose H ν v isOpen_univ con _ fun p hp =>
    hc.difference H ν (hp.weighted H) _⟩

end QINilpotent.PaperII.Weak
