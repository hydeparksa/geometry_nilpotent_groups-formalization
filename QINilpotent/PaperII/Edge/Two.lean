module

public import QINilpotent.PaperII.Edge.Parity

/-! The edge from a line to a root space of higher
multiplicity has Cartan numbers two and one. -/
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

theorem distinct (h : α ∈ positive G D) (s : δ (sharp T α) < 0) : α ≠ δ := by
  rintro rfl
  exact (sharp_pos (ne_of_positive h)).not_ge s.le

theorem numbers (c : Chamber G D) (a : α ∈ nodes G D) (b : δ ∈ nodes G D)
    (s : δ (sharp T α) < 0) (p : 2 ≤ multiplicity G α) (l : multiplicity G δ = 1) :
    -δ (coroot α) = 2 ∧ -α (coroot δ) = 1 := by
  obtain ⟨n,w,np⟩ := integer c a.1 b.1 s
  obtain ⟨j,u,jp⟩ := integer c b.1 a.1 (by rwa [sharp_symm])
  have t := strict b.1 a.1 s
  rw [w,u] at t ⊢
  obtain ⟨Y,y,ny⟩ := mem_adjointWeights.mp b.1.2
  have q : finrank ℝ (rootSpace G T (mirror α (-δ))) = 1 := (mirror_dim c a.1 _).trans l
  have v : Even n := even_degree q p (fun _ x => on_mirror c x y w)
    (fun _ x nx => survives c (ne_of_positive a.1) x nx y ny
      (different_nodes c a b (distinct a.1 s) x y) w)
  have f : n * j < 4 := by exact_mod_cast t
  have r : n < 4 := lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left n jp) f
  obtain ⟨k,g⟩ := v
  have e : n = 2 := by omega
  rw [e] at f ⊢
  have m : j = 1 := by omega
  simp [m]

end QINilpotent.PaperII.Edge
