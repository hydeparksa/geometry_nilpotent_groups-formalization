module

public import QINilpotent.PaperII.Minimal.Rank

/-! In a smallest counterexample every non-affine map has irreducible horizontal blocks. The normalising differential can be taken to preserve the proposed subspace. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff

universe u v w

variable {G : Type u} {L : Type v} {V : Type w}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (vol : Measure G) [IsHaarMeasure vol]

theorem irreducible_any (lower : smallerRank.{u,v,w} c (finrank ℝ V))
    (first : H.tensor.first = ⊥) {B : G ≃ G} {K J : ℝ≥0}
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) (bad : ¬ gradedAffine D B) :
    irreducibleBlocks H.horizontal vol B := by
  intro E inv
  obtain ⟨x,⟨a,ha⟩,good,fix⟩ :=
    ((H.ae_block vol hf).and ((ae_essential H.horizontal vol B).and inv)).exists
  have eq := fix a ha
  have ess := good a ha
  let A := LinearEquiv.ofBijective a (H.block_equiv hf hi ha).1
  obtain ⟨U,lim,gr,lift⟩ := ha
  let T := MulEquiv.ofBijective U (lim.bijective hf hi)
  have n : Normalised H.horizontal vol (normalise B x T) :=
    normalised_at (a := A) H.generates hf hi (mt (H.affine_iff hf hi).mpr bad) lim gr lift ess
  obtain ⟨_,f,g⟩ := n.bilip
  apply H.irreducible (μ := vol) lower first f g n.one n.attained n.moved
  have full := (measurePreserving_mul_left vol x).quasiMeasurePreserving.ae
    ((H.ae_block vol hf).and inv)
  filter_upwards [full] with y hy b hb
  obtain ⟨⟨d,hd⟩,rest⟩ := hy
  have hz := normalise_block (x := x) (A := T) (a := A)
    ((limitAt.symm (A := T) lim hi).tangent.lip hi) gr lift hd
  rw [inv_mul_cancel_left] at hz
  rw [hb.unique hz,Submodule.map_comp,rest _ hd,← eq,← Submodule.map_comp]
  have id : A.symm.toLinearMap.comp a = LinearMap.id := LinearMap.ext A.symm_apply_apply
  rw [id,Submodule.map_id,eq]

end QINilpotent.PaperII.Short
