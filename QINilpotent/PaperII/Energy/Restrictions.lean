module

public import QINilpotent.PaperII.Energy.Global

/-! The restriction in red:normalenergy. We write the prescribed
coset as a right coset. The two derivatives of the original map
contribute inverse factors on the inside, so these cancel. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {B : G ≃ G} {K J : ℝ≥0}

def blocksIn (μ : Measure G) (P : Horizontal e D V) (M : Subgroup (V ≃ₗ[ℝ] V)) (F : G → G) :=
  ∀ᵐ x ∂μ, ∃ a : V ≃ₗ[ℝ] V, a ∈ M ∧ blockAt P F x a.toLinearMap

def cosetBlocks (μ : Measure G) (P : Horizontal e D V) (M : Subgroup (V ≃ₗ[ℝ] V)) (F : G → G) :=
  ∃ b : V ≃ₗ[ℝ] V, ∀ᵐ x ∂μ, ∃ a : V ≃ₗ[ℝ] V, a ∈ M ∧ blockAt P F x (a*b).toLinearMap

def constrainedRigidity (μ : Measure G) (P : Horizontal e D V) (M : Subgroup (V ≃ₗ[ℝ] V)) :=
  ∀ (U : G ≃ G) (k l : ℝ≥0), LipschitzWith k U → LipschitzWith l U.symm →
    hasDegree μ e D U 1 → blocksIn μ P M U →
    (∃ R : ℝ, ∀ x, ‖P.p (U x) - P.p x‖ ≤ R) → ∃ z, ∀ x, U x = z * x

variable {M : Subgroup (V ≃ₗ[ℝ] V)}

theorem full_blocks (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) :
    blocksIn μ H.horizontal (fullGroup H.horizontal) B := by
  filter_upwards [H.ae_block μ hf] with x hx
  obtain ⟨a,ha⟩ := hx
  let A := LinearEquiv.ofBijective a (H.block_equiv hf hi ha).1
  exact ⟨A,blockAt.mem_fullGroup (a := A) ha hf hi,ha⟩

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem coset_transfer {P : Horizontal e D V} (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (hc : cosetBlocks μ P M B) (y : G) : blocksIn μ P M (transfer B y) := by
  obtain ⟨a,h⟩ := hc
  have inv := inverse_quasi D μ hf hi
  have m := (measurePreserving_mul_left μ y).quasiMeasurePreserving
  filter_upwards [inv.ae h,inv.ae (m.ae h)] with x hx hy
  obtain ⟨b,hb,db⟩ := hx
  obtain ⟨d,hd,dd⟩ := hy
  have h1 := db.symm hf hi
  rw [B.apply_symm_apply] at h1
  have h2 := dd.translated 1 y
  simp only [one_mul,inv_mul_cancel_left] at h2
  have h3 := h2.comp h1 (hf.comp (isometry_mul_left y).lipschitzWith)
  have he : (d*a).toLinearMap.comp (b*a).symm.toLinearMap = (d*b⁻¹).toLinearMap := by
    change ((d*a)*(b*a)⁻¹).toLinearMap = _
    rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  rw [he] at h3
  exact ⟨_,M.mul_mem hd (M.inv_mem hb),h3⟩

theorem affine_on_coset (h : constrainedRigidity μ H.horizontal M)
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (hc : cosetBlocks μ H.horizontal M B) : gradedAffine D B := by
  apply affine_of_conjugates H hf hi
  intro y hy
  obtain ⟨p,q⟩ := transfer_lip hf hi y
  exact h _ _ _ p q (shift_degree H μ hf hi y) (coset_transfer μ hf hi hc y)
    (transfer_bound H hf y hy)

theorem global_on_full (h : constrainedRigidity μ H.horizontal (fullGroup H.horizontal)) :
    globalAffinity D :=
  global_of_bounded H μ fun U _ _ hf hi hd => h U _ _ hf hi hd (full_blocks H μ hf hi)

end QINilpotent.PaperII.Energy
