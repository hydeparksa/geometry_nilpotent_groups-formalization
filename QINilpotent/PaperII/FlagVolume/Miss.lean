module

public import QINilpotent.PaperII.FlagVolume.Weight
public import QINilpotent.PaperII.Assignment.Volume

/-! One vertical vector landing in the complement suffices for
the projected contraction to vanish. No information on the other
slots of the transported volume is required. -/
@[expose] public section
namespace QINilpotent.PaperII.FlagVolume
open Module Filter Topology Set Metric Variation Adapted Forms Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {K P Q : Submodule ℝ L} {x y z : L} {α : Form L n} {q : ℕ}
    {v : V} {u : Basis (Fin (n+1)) ℝ P} {d : Fin (n+1) → ℕ}

omit [FiniteDimensional ℝ L] in
theorem wedge_kills (h : Kills K α) (ξ : L →L[ℝ] ℝ)
    (w : Fin (n+1) → L) (j : Fin (n+1)) (hk : w j ∈ K) (hz : ξ (w j) = 0) :
    wedge ξ α w = 0 := by
  rw [Forms.wedge_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases eq : j = k
  · rw [← eq,hz,zero_mul,smul_zero]
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq eq
  rw [h _ l hk,mul_zero,smul_zero]

theorem miss [FiniteDimensional ℝ V] (H : Stratified e D i c) (u : Basis (Fin (n+1)) ℝ P) (X : P →L[ℝ] L)
    (h : Kills K α) (x : P) (ne : x ≠ 0) (m : X x ∈ K) (z : H.first (X x) = 0) :
    b H (simple (X ∘ u)) α = 0 := by
  apply form_sep
  intro ξ
  let η := ξ.comp H.first.toContinuousLinearMap
  have kill : Kills (ℝ ∙ x) ((wedge η α).compContinuousLinearMap X) := by
    intro w j hj
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hj
    apply wedge_kills h η (X ∘ w) j
    · rw [Function.comp_apply,← ht,map_smul]
      exact K.smul_mem t m
    · change ξ (H.first (X (w j))) = 0
      rw [← ht,map_smul,map_smul,z,smul_zero,map_zero]
  have zero := kill.above (by rw [finrank_span_singleton ne,finrank_eq_card_basis u,
    Fintype.card_fin,add_comm])
  rw [map_zero]
  change η (contract (simple (X ∘ u)) α) = 0
  rw [contract_eq]
  exact DFunLike.congr_fun zero ⇑u

end QINilpotent.PaperII.FlagVolume
