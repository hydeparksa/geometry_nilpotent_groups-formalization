module

public import QINilpotent.PaperI.ConeContact.Coordinates

/-! Paper I §8, the two linear contact equations. The comparison on the displacement span eliminates all nonlinear terms, also in the presence of a common kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology NNReal MeasureTheory Measure

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [IsIsometricSMul G G] {B : G ≃ G} {K J : ℝ≥0}

theorem linear_contact (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (one : B 1 = 1) (h : blockAt H.horizontal B 1 LinearMap.id) :
    System H B := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  let N := errors H.horizontal B LinearMap.id
  let u := offset H.horizontal B
  let w := middle H B
  let z := third H B
  have m (x : G) : u x ∈ N := Submodule.subset_span ⟨x,rfl⟩
  have r : ∀ a ∈ N, ∀ v x, H.tensor.T a v (u x) = 0 :=
    fun _ n v x => errors_triple H hf hi one h n v _ (m x)
  have contact : ContactLines haar H.horizontal H.tensor u w z := H.truncation.law.contact_map haar hf
  obtain ⟨_,lip⟩ := (centred H.generates hf one h).offset_lip H.horizontal
  have fixed := contact.constant lip.continuous H.generates.top m r
  have unit : w 1 = 0 := by
    ext v
    change H.truncation.w (1⁻¹ * B 1) v = 0
    rw [one,inv_one,one_mul,read_one]
  refine ⟨fun a => contact.second lip.continuous (mixed_zero m r a),fun a => ?_⟩
  have d := contact.third lip m r fixed a
  have q : corrected H.horizontal u w z = z := by
    funext g
    simp [corrected,unit]
  rw [q] at d
  simpa only [PaperII.centred,unit,LinearMap.zero_apply,sub_zero] using! d

end QINilpotent.PaperI.Cones
