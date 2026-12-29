module

public import QINilpotent.PaperII.Edge.Double

/-! Paper II §7, common:edge. The two orthogonal non-zero
vectors would have to belong to the same reflected root line. -/
@[expose] public section
namespace QINilpotent.PaperII.Edge
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}

theorem absence (c : Chamber G D) (a : α ∈ nodes G D) (b : δ ∈ nodes G D)
    (s : δ (sharp T α) < 0) (l : multiplicity G δ = 1) (w : -δ (coroot α) = 2) :
    Reduced G α := by
  intro t
  obtain ⟨Z,z,nz⟩ := mem_adjointWeights.mp t
  obtain ⟨X,x,nx⟩ := mem_adjointWeights.mp a.1.2
  obtain ⟨Y,y,ny⟩ := mem_adjointWeights.mp b.1.2
  have k := different_nodes c a b (distinct a.1 s) x y
  have e : -δ (coroot α) = ((2 : ℕ) : ℝ) := by simpa
  have d : finrank ℝ (rootSpace G T (mirror α (-δ))) = 1 := (mirror_dim c a.1 _).trans l
  have m : br Z Y ∈ rootSpace G T (mirror α (-δ)) := by
    rw [mirror,LinearMap.neg_apply,w,two_smul,
      show -δ - (α+α) = -(α+α) + -δ by abel]
    exact root_bracket c.closed z y
  have h := ne_of_positive a.1
  have u := lower_ne c z y nz ny (by rw [map_add,map_add]; exact add_neg s s)
  exact line_nonzero (on_mirror c x y e) (survives c h x nx y ny k e) d m u
    (perpendicular c h x z k)

theorem common_edge (c : Chamber G D) (b : δ ∈ nodes G D) (a : α ∈ nodes G D)
    (s : δ (sharp T α) < 0) (l : multiplicity G δ = 1) (p : 2 ≤ multiplicity G α) :
    -δ (coroot α) = 2 ∧ -α (coroot δ) = 1 ∧ Reduced G α := by
  obtain ⟨w,v⟩ := numbers c a b s p l
  exact ⟨w,v,absence c a b s l w⟩

end QINilpotent.PaperII.Edge
