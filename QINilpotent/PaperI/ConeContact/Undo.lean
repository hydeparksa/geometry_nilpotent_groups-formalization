module

public import QINilpotent.PaperI.ConeContact.Centred
public import QINilpotent.PaperII.Minimal.Normalise

/-! Undoing normalisation at an arbitrary point. The base point of the map and its point of differentiation play different roles. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology NNReal MeasureTheory Measure

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [IsIsometricSMul G G] {B : G ≃ G} {K J : ℝ≥0}
    {a : V →ₗ[ℝ] V} {o : G} {ι : Type*} (f : Flag.Frame H.tensor ι)

theorem full_invariant (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (h : blockAt H.horizontal B o a) {v : V} (hv : v ∈ f.layer 1) :
    a v ∈ f.layer 1 := by
  obtain ⟨bij,k,e⟩ := H.block_equiv hf hi h
  let g := LinearEquiv.ofBijective a bij
  have inv := f.invariant 1 g (Flag.symmetry_of_pair (k := k) e) v
  have w : f.high 1 = f.layer 1 := by
    ext x
    rw [f.high_mem,f.layer_mem]
    exact ⟨fun p i n => le_antisymm (f.bounds i).2 (p _ n),fun p i n => (p i n).ge⟩
  rw [w] at inv
  exact inv.mpr hv

omit [FiniteDimensional ℝ V] [IsIsometricSMul G G] in
theorem offset_relation {A : G ≃* G}
    (lift : ∀ v, A (H.horizontal.lift v) = H.horizontal.lift (a v)) (x : G) :
    a (offset H.horizontal (normalise B o A) (o⁻¹*x)) =
      (H.horizontal.p (B x) - a (H.horizontal.p x)) -
      (H.horizontal.p (B o) - a (H.horizontal.p o)) := by
  let P := H.horizontal
  have q := H.generates.project (A := A.toMonoidHom) lift
  unfold offset
  rw [map_sub,← q]
  change P.p (A (normalise B o A (o⁻¹*x))) - a (P.p (o⁻¹*x)) =
    P.p (B x) - a (P.p x) - (P.p (B o) - a (P.p o))
  rw [normalise_apply,A.apply_symm_apply,mul_inv_cancel_left,P.add,P.inv,P.add,P.inv,map_add,map_neg]
  abel

theorem reduction (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (h : blockAt H.horizontal B o a) :
    ∃ C : G ≃ G, Centred D C ∧ System H C ∧ ∀ x,
      a (offset H.horizontal C (o⁻¹*x)) =
        (H.horizontal.p (B x) - a (H.horizontal.p x)) -
        (H.horizontal.p (B o) - a (H.horizontal.p o)) := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  let g := LinearEquiv.ofBijective a (H.block_equiv hf hi h).1
  obtain ⟨F,m,r,l⟩ := h
  let A := MulEquiv.ofBijective F (m.bijective hf hi)
  have lim : limitAt D B o A := m
  have n := normalise_block (x := o) (a := g) ((lim.symm hi).tangent.lip hi) r l
    (b := g.toLinearMap) (y := o) ⟨F,m,r,l⟩
  have eq : g.symm.toLinearMap.comp g.toLinearMap = LinearMap.id :=
    LinearMap.ext fun v => g.symm_apply_apply v
  rw [inv_mul_cancel,eq] at n
  obtain ⟨u,v⟩ := normalise_lipschitz lim hf hi
  exact ⟨_,centred H.generates u normalise_one n,
    linear_contact H u v normalise_one n,offset_relation H (A := A) l⟩

end QINilpotent.PaperI.Cones
