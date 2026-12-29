module

public import QINilpotent.PaperI.ExteriorSelect.Iterate

/-! The required second-letter reading on an ordinary inner bracket
and on the higher exterior bracket (eq:bottom). -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Filter Topology


namespace Exterior
open Mark Detection Scaling Loops
variable {M U : Type*} [LieRing M] [LieAlgebra ℝ M] [AddCommGroup U] [Module ℝ U]
    {I : LieIdeal ℝ M} (V : Piece I (second I) U) (p : Dual ℝ M)
    (kill : ∀ a ∈ fourth I, p a = 0)
    {n : ℕ} (A : Ordered.Diagonal (tensor V p) (Fin n))
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {B : L →ₗ[ℝ] M}
    (b : FirstMap e B I) (hc : Central I)
    (image : ∀ a v, V.act B a v ∈ (tensor V p).first)
variable (X : L) (i : Fin n)
variable (m : Measurement V p A B X i) (J : SecondMark e I B)
    {Y : L} (hy : Y ∈ FirstMap.inner B I)
variable (derived_iff : ∀ a ∈ FirstMap.inner B I,
      V.p (B a) = 0 ↔ a ∈ derived e (FirstMap.inner B I))

include kill

theorem simple {E : L} (hE : E ∈ FirstMap.inner B I) (he : V.p (B E) = A.e i)
    (hy : Y ∈ FirstMap.inner B I) (hs : V.p (B Y) = A.s i) :
    e.ad E Y ∈ derived e (FirstMap.inner B I) ∧ psi V p (J.ref (e.ad E Y)) = A.x i := by
  refine ⟨Submodule.subset_span ⟨_,hE,_,hy,rfl⟩,?_⟩
  have hh : psi V p (J.ref (e.ad E Y)) = psi V p ⁅J.ref E,J.ref Y⁆ := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact LinearMap.ext (fun u => Powers.secondRow_kill V p kill u (J.ad _ _))
  rw [hh]
  ext u
  rw [psi_apply,Powers.second_bracket V p kill _ (J.inner hE) (J.inner hy),J.agree,
    J.agree,he,hs,A.last,A.xe,ite_eq_left rfl,mul_one]

include b hc image derived_iff

theorem bottom [LieModule.IsNilpotent M M] (hk : 2 ≤ m.k) :
    ∃ F ∈ FirstMap.inner B I, A.x i (V.p (B F)) = 0 ∧
      ((e.ad X) ^ m.k) F ∈ derived e (FirstMap.inner B I) ∧
      psi V p (J.ref (((e.ad X) ^ m.k) F)) = A.x i := by
  obtain ⟨z,hz,h₀,h₁,h₂⟩ := m.bottom hk
  obtain ⟨F,hF⟩ := b.marking_onto V (V.p z)
  have he : V.p (B F.val) = V.p z := hF
  refine ⟨F.val,F.property,he ▸ ?_,?_,?_⟩
  · exact h₀
  · rw [← derived_iff _ (inner_iterate b X F.property _),a_iterate V b X F.property,
      he,← V_iterate V X hz,V.kill _ h₁]
  exact (second_iterate V p kill b hc image X J F.property hz he m.pos).trans h₂

end Exterior

end QINilpotent.PaperI
