module

public import QINilpotent.PaperII.Orbit.Invariant

/-! Local product coordinates in two orders. The first factor can be
chosen in the lowering space or the orthogonal subgroup. -/
@[expose] public section
namespace QINilpotent.PaperII.Orbit
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F W : Submodule ℝ V}

open NormedSpace

omit [FiniteDimensional ℝ V] in
theorem exp_as_flow (X : V →L[ℝ] V) : exp X = flow X 1 := by rw [flow,one_smul]

theorem local_three (hg : ClosedGroup G) {P Q R : Submodule ℝ (V →L[ℝ] V)}
    (e : P ⊔ Q ⊔ R = alg G) :
    ∀ᶠ A in 𝓝 1, A ∈ operators G → ∃ X ∈ P, ∃ Y ∈ Q, ∃ Z ∈ R,
      A = exp X * exp Y * exp Z := by
  apply hg.local_chart
  · rw [← e]
    have pq : Param (P ⊔ Q) (fun B => ∃ X ∈ P, ∃ Y ∈ Q, B = exp X * exp Y) := by
      have u (S : Submodule ℝ (V →L[ℝ] V)) : Param S (fun B => ∃ X ∈ S, B = exp X) :=
        param_exp fun X x => ⟨X,x,rfl⟩
      apply (u P).product (u Q)
      rintro _ _ ⟨X,x,rfl⟩ ⟨Y,y,rfl⟩
      exact ⟨X,x,Y,y,rfl⟩
    have r : Param R (fun B => ∃ X ∈ R, B = exp X) := param_exp fun X h => ⟨X,h,rfl⟩
    apply pq.product r
    rintro _ _ ⟨X,x,Y,y,rfl⟩ ⟨Z,z,rfl⟩
    exact ⟨X,x,Y,y,Z,z,rfl⟩
  · rintro _ ⟨X,x,Y,y,Z,z,rfl⟩
    have m : P ⊔ Q ⊔ R ≤ alg G := e.le
    exact operators_mul (operators_mul
      (hg.exp_mem (m (Submodule.mem_sup_left (Submodule.mem_sup_left x))))
      (hg.exp_mem (m (Submodule.mem_sup_left (Submodule.mem_sup_right y)))))
      (hg.exp_mem (m (Submodule.mem_sup_right z)))

theorem local_triangular (t : Torus G T) (hg : ClosedGroup G) (r : Regular G D) :
    ∀ᶠ A in 𝓝 1, A ∈ operators G → ∃ X ∈ lowering G D, ∃ Y ∈ rootSpace G T 0,
      ∃ Z ∈ raising G D, A = exp X * exp Y * exp Z :=
  local_three hg (t.triangular hg r)

theorem local_compact (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G) (r : Regular G D) :
    ∀ᶠ A in 𝓝 1, A ∈ operators G → ∃ B ∈ principal (K G), ∃ Y ∈ rootSpace G T 0,
      ∃ Z ∈ raising G D, A = B * exp Y * exp Z := by
  filter_upwards [local_three hg (t.compact_sum hg p r)] with A h
  intro a
  obtain ⟨X,x,Y,y,Z,z,e⟩ := h a
  exact ⟨_,hg.closed_K.exp_principal x,Y,y,Z,z,e⟩

theorem split_neutral (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (x : X ∈ rootSpace G T 0) : ∃ H : T, ∃ Y ∈ skewCentraliser G T, exp X = exp H.val * exp Y := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℝ] V)
  rw [← t.neutral_sum hg p] at x
  obtain ⟨H,h,Y,y,rfl⟩ := Submodule.mem_sup.mp x
  have b := (mem_neutral.mp y.1).2 H h
  have c : Commute Y H := sub_eq_zero.mp b
  exact ⟨⟨H,h⟩,Y,y,exp_add_of_commute c.symm⟩

end QINilpotent.PaperII.Orbit
