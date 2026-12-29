module

public import QINilpotent.PaperII.FaceOrbit.Twist

/-! The finite family of connected orbits indexed by the
distinct translates under the chamber group. -/
@[expose] public section
namespace QINilpotent.PaperII.FaceOrbit
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

theorem describe (g : Generated G D μ) (j : J ⊆ nodes G D) (u : E ∈ tops G D (piece μ J)) :
    ∃ I ⊆ nodes G D, E = piece μ I := by
  obtain ⟨A,k,rfl⟩ := u
  exact ⟨_,nodes_image g.toChamber k j,translate g k J⟩

theorem finite (g : Generated G D μ) (j : J ⊆ nodes G D) :
    (tops G D (piece μ J)).Finite := by
  refine ((finite_nodes g.toChamber).powerset.image (piece μ)).subset fun E u => ?_
  obtain ⟨I,i,e⟩ := describe g j u
  exact ⟨I,i,e.symm⟩

theorem cover (c : Chamber G D) (E : Submodule ℝ V) :
    OrbitForms.Cover G E (fun i : tops G D E => i.val) := by
  intro A a
  obtain ⟨B,b,C,k,rfl⟩ := c.torus.factors c.closed c.polar c.regular a
  exact ⟨⟨_,C,k,rfl⟩,B,b,(push_mul _ _ _).symm⟩

def Wide (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (μ : T →ₗ[ℝ] ℝ)
    (J : Set (T →ₗ[ℝ] ℝ)) : Prop :=
  ∀ A, ∀ k : A ∈ operators (Mstar G D),
    let I := (mem_Mstar.mp k).1.twist '' J
    piece μ J ≠ piece μ I → finrank ℝ (piece μ (J ∩ I)) + 2 ≤ finrank ℝ (piece μ J)

theorem at_base (g : Generated G D μ) (j : J ⊆ nodes G D) (w : Wide G D μ J)
    (u : F ∈ tops G D (piece μ J)) (d : piece μ J ≠ F) :
    finrank ℝ ↥(piece μ J ⊓ F) + 2 ≤ finrank ℝ (piece μ J) := by
  obtain ⟨A,k,rfl⟩ := u
  rw [translate g k] at d ⊢
  rw [intersection g j (nodes_image g.toChamber k j)]
  exact w _ k d

theorem twice (g : Generated G D μ) (j : J ⊆ nodes G D) (w : Wide G D μ J)
    (u : E ∈ tops G D (piece μ J)) (v : F ∈ tops G D (piece μ J)) (d : E ≠ F) :
    finrank ℝ ↥(E ⊓ F) + 2 ≤ finrank ℝ (piece μ J) := by
  obtain ⟨A,m,e⟩ := top_transitive u (mem_tops _ _ _)
  have f : Function.Injective A.toLinearMap := by
    obtain ⟨a,_,rfl⟩ := m
    exact a.injective
  have n : piece μ J ≠ push A F := fun l =>
    d (Submodule.map_injective_of_injective f (e.trans l))
  have b := at_base g j w (translate_top m v) n
  rw [← push_finrank m (E ⊓ F),push,Submodule.map_inf _ f]
  change finrank ℝ ↥(push A E ⊓ push A F) + 2 ≤ _
  rwa [e]

theorem separated (g : Generated G D μ) (j : J ⊆ nodes G D) (w : Wide G D μ J) :
    OrbitForms.Separated (finrank ℝ (piece μ J)) G (fun i : tops G D (piece μ J) => i.val) := by
  intro u v d A a
  obtain ⟨I,i,e⟩ := describe g j v.property
  obtain ⟨S,h,f⟩ := describe g j u.property
  refine le_trans (Nat.add_le_add_right ?_ 2)
    (twice g j w v.property u.property (fun z => d (Subtype.ext z.symm)))
  have t (P Q : Submodule ℝ V) (x : P = piece μ I) (y : Q = piece μ S) :
      finrank ℝ ((push A P).map Q.orthogonalProjectionOnto.toLinearMap) ≤ finrank ℝ ↥(P ⊓ Q) := by
    subst P Q
    exact bound g i h a
  exact t _ _ e f

end QINilpotent.PaperII.FaceOrbit
