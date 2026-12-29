module

public import QINilpotent.PaperII.Minimal.Automorphism

/-! Affinity of the first projection is equivalent to affinity of
the original map. The automorphism is obtained by left translation
and the uniqueness of Lipschitz lifts. -/
@[expose] public section
namespace QINilpotent.PaperII
open NNReal

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] [IsIsometricSMul G G] {K : ℝ≥0} {B : G ≃ G}

def gradedAffine (D : Dilations G) (F : G → G) : Prop :=
  ∃ A : G ≃* G, GradedAut D A ∧ ∀ x, F x = F 1 * A x

def globalAffinity (D : Dilations G) : Prop :=
  ∀ (B : G ≃ G) (K J : ℝ≥0), LipschitzWith K B → LipschitzWith J B.symm → gradedAffine D B

theorem Stratified.affine_iff (hf : LipschitzWith K B) {J : ℝ≥0} (hi : LipschitzWith J B.symm) :
    gradedAffine D B ↔ ∃ a : V →ₗ[ℝ] V, ∀ x,
      H.horizontal.p (B x) = H.horizontal.p (B 1) + a (H.horizontal.p x) := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  let f := B.trans (Equiv.mulLeft (B 1)⁻¹)
  have lip : LipschitzWith (1*K) f := (isometry_mul_left (B 1)⁻¹).lipschitzWith.comp hf
  have unit : f 1 = 1 := inv_mul_cancel _
  constructor
  · rintro ⟨A,_,h⟩
    have l : LipschitzWith (1*K) A := by
      have he : (A : G → G) = f := by funext x; exact (inv_mul_eq_iff_eq_mul.mpr (h x)).symm
      rwa [he]
    obtain ⟨a,ha⟩ := H.hom_lift (A := A.toMonoidHom) l
    refine ⟨a,fun x => ?_⟩
    rw [h x,H.horizontal.add]
    exact congrArg (H.horizontal.p (B 1) + ·) (H.generates.project ha _)
  · rintro ⟨a,h⟩
    have proj (x : G) : H.horizontal.p (f x) = a (H.horizontal.p x) := by
      change H.horizontal.p ((B 1)⁻¹ * B x) = _
      rw [H.horizontal.add,H.horizontal.inv,h x,neg_add_cancel_left]
    have mul := H.mul_of_projection lip unit (fun x y => by
      rw [proj,proj,proj,H.horizontal.add,map_add])
    let A : G ≃* G := { f with map_mul' := mul }
    obtain ⟨b,hb⟩ := H.hom_lift (A := A.toMonoidHom) lip
    have hc : Continuous A.symm :=
      hi.continuous.comp (isometry_mul_left ((B 1)⁻¹)⁻¹).continuous
    exact ⟨A,⟨lip.continuous,hc,H.hom_graded hb⟩,fun x => (mul_inv_cancel_left _ _).symm⟩

theorem Stratified.global_iff : globalAffinity D ↔ affineProjection H.horizontal :=
  ⟨fun h B k j hf hi => (H.affine_iff hf hi).mp (h B k j hf hi),
   fun h B k j hf hi => (H.affine_iff hf hi).mpr (h B k j hf hi)⟩

end QINilpotent.PaperII
