module

public import QINilpotent.PaperII.Higher.Infinitesimal

/-! A deletion that loses two distinct weights lowers the dimension by at least two. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}

def Uses (J : Set (T →ₗ[ℝ] ℝ)) (α ξ : T →ₗ[ℝ] ℝ) :=
  ∃ δ ∈ AddSubmonoid.closure J, ξ = α + δ

omit [FiniteDimensional ℝ V] in
theorem Uses.mem (u : Uses J α ξ) (a : α ∈ J) : ξ ∈ AddSubmonoid.closure J := by
  obtain ⟨_,m,rfl⟩ := u
  exact add_mem (AddSubmonoid.subset_closure a) m

theorem Uses.missing (u : Uses J α ξ) (a : α ∈ J) (j : J ⊆ nodes M D)
    (o : Outside M D I H) (n : α ∉ I) : μ - ξ ∉ Parabolic.weights μ I := by
  intro l
  obtain ⟨δ,m,rfl⟩ := u
  have v := loss_vanish o.vanish l.2
  rw [sub_sub_cancel,LinearMap.add_apply,o.unit _ (j a) n] at v
  have b := (o.exact (AddSubmonoid.closure_mono j m)).1
  linarith

namespace Frame
variable (f : Frame M D μ x)
include f

theorem two_missing (j : J ⊆ nodes M D) (a : α ∈ J)
    (u : Uses J α ξ) (v : Uses J α η) (n : ξ ≠ η)
    (r : μ-ξ ∈ hWeights T) (s : μ-η ∈ hWeights T) (i : I ⊆ nodes M D) (k : α ∉ I) :
    finrank ℝ ↥(piece μ J ⊓ piece μ I) + 2 ≤ finrank ℝ (piece μ J) := by
  obtain ⟨Z,o⟩ := outside f.toChamber i
  obtain ⟨y,h,g⟩ := mem_weights.mp r
  obtain ⟨z,l,w⟩ := mem_weights.mp s
  exact Path.gains_two (in_piece (by rw [sub_sub_cancel]; exact u.mem a) h)
    (in_piece (by rw [sub_sub_cancel]; exact v.mem a) l)
    (off_face f.torus.toCommuting (u.missing a j o k) h)
    (off_face f.torus.toCommuting (v.missing a j o k) l)
    (line_pair h g l w (fun e => n (sub_right_inj.mp e)))

theorem wide_of_full (j : J ⊆ nodes M D) (u : Wall.Full J ξ) (r : μ-ξ ∈ hWeights T)
    (s : ∀ α ∈ J, ∃ η, Uses J α η ∧ ξ ≠ η ∧ μ-η ∈ hWeights T) :
    FaceOrbit.Wide M D μ J := by
  apply Wall.wide_of_drop f.toGenerated j
  intro α a I i k
  obtain ⟨η,v,n,l⟩ := s α a
  exact f.two_missing j a (u.contains α a) v n r l i k

end Frame

end QINilpotent.PaperII.Higher
