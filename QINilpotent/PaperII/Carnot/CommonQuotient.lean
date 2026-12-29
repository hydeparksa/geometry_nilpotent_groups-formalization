module

public import QINilpotent.PaperII.Carnot.Comparison
public import QINilpotent.PaperII.Carnot.QuotientLimit

/-! Paper II §2, after red:shift. Every global bilipschitz map
descends through the ideal of the common kernel. Its differential
descends at every point where it exists. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified
open MeasureTheory Measure NNReal TopologicalSpace

attribute [local instance] Horizontal.normal_I Horizontal.closed_I homogeneousQuotient
  Submodule.isClosed_of_finiteDimensional isometric_quotient

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] [IsIsometricSMul G G]
    {B : G ≃ G} {K J : ℝ≥0} {x : G} {a : V →ₗ[ℝ] V}

theorem quotient_block {E : Submodule ℝ V} (hi : LipschitzWith J B.symm)
    (h : carriesCosets B (H.horizontal.I E)) (ha : blockAt H.horizontal B x a) :
    ∃ b, blockAt (H.quotient E).horizontal h.quotient x b ∧
      ∀ v, b (E.mkQ v) = E.mkQ (a v) := by
  have respect : respects B (H.horizontal.I E) := by
    intro g y hy
    exact QuotientGroup.eq.mp (congrArg h.quotient (QuotientGroup.eq.mpr hy))
  have inv := ha.invariant hi respect
  let b := E.mapQ E a (Submodule.map_le_iff_le_comap.mp inv.le)
  obtain ⟨A,lim,gr,lift⟩ := ha
  let d := H.ideal_invariant E
  let T := QuotientGroup.map _ _ A (lim.preserves d h)
  refine ⟨b,⟨T,lim.quotient d h,lim.graded_quotient d h gr,?_⟩,fun _ => rfl⟩
  intro z
  obtain ⟨v,rfl⟩ := E.mkQ_surjective z
  change T ((H.quotient E).horizontal.lift (E.mkQ v)) = (H.quotient E).horizontal.lift (E.mkQ (a v))
  rw [H.quotient_lift,H.quotient_lift]
  exact congrArg QuotientGroup.mk (lift v)

theorem retained {E : Submodule ℝ V} (h : E ≤ H.tensor.common) {j : ℕ} (hj : 2 ≤ j) :
    Set.BijOn (H.idealSpace E).mkQ (stratum e i j : Set L)
      (stratum (H.quotientChart E) (H.quotientIncl E) j : Set (L ⧸ H.idealSpace E)) := by
  rw [← H.quotient_stratum]
  refine ⟨fun x hx => ⟨x,hx,rfl⟩,?_,fun y hy => hy⟩
  intro x hx y hy he
  have hz := H.common_layer h ((Submodule.Quotient.eq _).mp he) hj
  rw [map_sub,H.layer_eq hx,H.layer_eq hy] at hz
  exact sub_eq_zero.mp hz

theorem quotient_common : (H.quotient H.tensor.common).tensor.common = ⊥ := by
  let C := H.tensor.common
  apply bot_unique
  intro z hz
  obtain ⟨v,rfl⟩ := C.mkQ_surjective z
  apply (Submodule.Quotient.mk_eq_zero C).mpr
  apply H.tensor.mem_common.mpr
  intro a b
  have eq := (Triple.mem_common _).mp hz (C.mkQ a) (C.mkQ b)
  rw [H.quotient_tensor] at eq
  exact (H.common_triple (E := C) le_rfl _ _ _).mp eq

theorem block_common (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (ha : blockAt H.horizontal B x a) : H.tensor.common.map a = H.tensor.common := by
  obtain ⟨bij,k,hk⟩ := H.block_equiv hf hi ha
  let g := LinearEquiv.ofBijective a bij
  ext v
  obtain ⟨v,rfl⟩ := g.surjective v
  exact (map_member (g := g)).trans (H.tensor.common_iff g k hk v).symm

theorem common_cosets (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) :
    carriesCosets B (H.horizontal.I H.tensor.common) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  exact (H.normal H.tensor.common (μ := haar) hf hi
    (Filter.Eventually.of_forall fun _ _ h => H.block_common hf hi h)).2.1

theorem descends (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) :
    let F := (H.common_cosets hf hi).quotient
    LipschitzWith K F ∧ LipschitzWith J F.symm ∧
    ∀ x a, blockAt H.horizontal B x a →
      ∃ b, blockAt (H.quotient H.tensor.common).horizontal F x b ∧
        ∀ v, b (H.tensor.common.mkQ v) = H.tensor.common.mkQ (a v) := by
  let h := H.common_cosets hf hi
  obtain ⟨l,m⟩ := h.bilip (H.horizontal.closed_I _) hf hi
  exact ⟨l,m,fun _ _ ha => H.quotient_block hi h ha⟩

end QINilpotent.PaperII.Stratified
