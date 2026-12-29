module

public import QINilpotent.PaperII.Minimal.Chain

/-! The essential range can be defined directly from the relation
between a point and its first block. Second countability places
almost every block in this range. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Measure Filter Topology NNReal TopologicalSpace Set

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    {x : G} {F U : G → G} {B : G ≃ G} {K J : ℝ≥0}
    {a b : V →ₗ[ℝ] V}
    [FiniteDimensional ℝ V] [MeasurableSpace G] {μ : Measure G}

def essentialBlock (P : Horizontal e D V) (μ : Measure G) (F : G → G) (a : V →ₗ[ℝ] V) : Prop :=
  ∀ U ∈ 𝓝 a.toContinuousLinearMap,
    ∃ᶠ x in ae μ, ∃ b, blockAt P F x b ∧ b.toContinuousLinearMap ∈ U

theorem ae_essential (P : Horizontal e D V) (μ : Measure G) (F : G → G) :
    ∀ᵐ x ∂μ, ∀ a, blockAt P F x a → essentialBlock P μ F a := by
  obtain ⟨B,hB,_,basis⟩ := exists_countable_basis (V →L[ℝ] V)
  let W (x : G) (U : Set (V →L[ℝ] V)) :=
    ∃ b, blockAt P F x b ∧ b.toContinuousLinearMap ∈ U
  have full : ∀ᵐ x ∂μ, ∀ U ∈ B, W x U → ∃ᶠ y in ae μ, W y U := by
    apply (ae_ball_iff hB).mpr
    intro U _
    by_cases h : ∃ᶠ y in ae μ, W y U
    · exact Eventually.of_forall fun _ _ => h
    · exact (not_frequently.mp h).mono fun _ hn hx => (hn hx).elim
  filter_upwards [full] with x hx
  intro a ha U hU
  obtain ⟨T,ht,mem,sub⟩ := basis.mem_nhds_iff.mp hU
  apply (hx T ht ⟨a,ha,mem⟩).mono
  rintro y ⟨b,hb,h⟩
  exact ⟨b,hb,sub h⟩

theorem essentialBlock.closed (h : essentialBlock P μ F a)
    {S : Set (V →L[ℝ] V)} (hc : IsClosed S)
    (full : ∀ᵐ x ∂μ, ∀ b, blockAt P F x b → b.toContinuousLinearMap ∈ S) :
    a.toContinuousLinearMap ∈ S := by
  by_contra hn
  obtain ⟨x,⟨b,hb,mem⟩,hx⟩ := ((h Sᶜ (hc.isOpen_compl.mem_nhds hn)).and_eventually full).exists
  exact mem (hx b hb)

theorem essentialBlock.mapsTo (h : essentialBlock P μ F a)
    {E U : Submodule ℝ V} (full : ∀ᵐ x ∂μ, ∀ b, blockAt P F x b → E.map b ≤ U) :
    E.map a ≤ U := by
  rintro _ ⟨v,hv,rfl⟩
  refine h.closed (S := {f | f v ∈ U})
    (U.isClosed_of_finiteDimensional.preimage (continuous_id.clm_apply continuous_const)) ?_
  exact full.mono fun _ hx b hb => hx b hb ⟨v,hv,rfl⟩

variable [IsTopologicalGroup G] [IsMulLeftInvariant μ] [BorelSpace G]

theorem essentialBlock.transform (h : essentialBlock P μ F a) (z : G) (T : V →ₗ[ℝ] V)
    (rule : ∀ x b, blockAt P F x b → blockAt P U (z⁻¹*x) (T.comp b)) :
    essentialBlock P μ U (T.comp a) := by
  let m (b : V →L[ℝ] V) := T.toContinuousLinearMap.comp b
  have cm : Continuous m := continuous_const.clm_comp continuous_id
  intro S hs bad
  have large := h (m ⁻¹' S) ((cm.tendsto a.toContinuousLinearMap) hs)
  have avoid := (measurePreserving_mul_left μ z⁻¹).quasiMeasurePreserving.ae bad
  obtain ⟨x,⟨b,hb,hbS⟩,hx⟩ := (large.and_eventually avoid).exists
  exact hx ⟨T.comp b,rule x b hb,hbS⟩

end QINilpotent.PaperII
