module

public import QINilpotent.PaperII.Orbit.Translates

/-! Irreducibility gives the sum of all the cyclic subspaces. No
assumption of irreducibility for the identity component is used. -/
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

theorem full_span (hi : Adapted.Irreducible G) (n : x ≠ 0) (h : ∀ A ∈ operators G, A x ∈ E) :
    E = ⊤ := by
  let L := Submodule.span ℝ ((fun A => A x) '' operators G)
  have w : x ∈ L := Submodule.subset_span ⟨_,one_mem _,rfl⟩
  have stable (a : V ≃ₗ[ℝ] V) (m : a ∈ G) : L.map a.toLinearMap = L := by
    apply push_eq (mem_operators.mpr m)
    change L ≤ L.comap (operator a).toLinearMap
    apply Submodule.span_le.mpr
    rintro _ ⟨B,b,rfl⟩
    exact Submodule.subset_span (R := ℝ) (s := (fun A : V →L[ℝ] V => A x) '' operators G)
      ⟨_,operators_mul (mem_operators.mpr m) b,rfl⟩
  have sub : L ≤ E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨B,b,rfl⟩
    exact h B b
  rcases hi L stable with u|u
  · rw [u,Submodule.mem_bot] at w
    exact (n w).elim
  · rw [u] at sub
    exact top_unique sub

theorem summand_span (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) (hi : Adapted.Irreducible G) (h : Highest G D μ) :
    (⨆ E ∈ tops G D (hSpace T μ), cyclic G E) = ⊤ := by
  obtain ⟨x,u,n⟩ := mem_weights.mp h.occurs
  apply full_span hi n
  intro A a
  obtain ⟨B,b,C,c,rfl⟩ := t.factors hg p r a
  have w : push C (hSpace T μ) ∈ tops G D (hSpace T μ) := ⟨C,c,rfl⟩
  exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem w
    (mem_cyclic (A := B) (x := C x) (E := push C (hSpace T μ)) b ⟨x,u,rfl⟩))

theorem summand_independent (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) (h : Highest G D μ) :
    iSupIndep (fun E : tops G D (hSpace T μ) => cyclic G E.val) := by
  apply OrthogonalFamily.independent
  intro E F n x y
  have d : F.val ≠ E.val := fun e => n (Subtype.ext e.symm)
  exact (summand_orthogonal t hg p r h F.property E.property d y.property) _ x.property

end QINilpotent.PaperII.Orbit
