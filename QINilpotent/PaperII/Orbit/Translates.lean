module

public import QINilpotent.PaperII.Orbit.Cyclic

/-! Index the summands by the distinct translated subspaces themselves.
The chamber stabiliser moves them transitively. -/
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

def tops (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (E : Submodule ℝ V) : Set (Submodule ℝ V) :=
  {F | ∃ A ∈ operators (Mstar G D), push A E = F}

theorem mem_tops (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (E : Submodule ℝ V) : E ∈ tops G D E :=
  ⟨1,one_mem _,push_one _⟩

theorem translate_top (a : A ∈ operators (Mstar G D)) (u : F ∈ tops G D E) :
    push A F ∈ tops G D E := by
  obtain ⟨B,b,rfl⟩ := u
  exact ⟨_,operators_mul a b,push_mul _ _ _⟩

theorem top_transitive (u : F ∈ tops G D E) (v : W ∈ tops G D E) :
    ∃ A ∈ operators (Mstar G D), push A F = W := by
  obtain ⟨B,b,rfl⟩ := u
  obtain ⟨C,c,rfl⟩ := v
  refine ⟨_,operators_mul c (adj_Mstar b),?_⟩
  rw [← push_mul,mul_assoc,(mem_K.mp (mem_Mstar.mp b).1.orthogonal).2,mul_one]

theorem translated_weight (h : Highest G D μ) (u : F ∈ tops G D (hSpace T μ)) :
    ∃ ν, Highest G D ν ∧ F = hSpace T ν := by
  obtain ⟨A,a,rfl⟩ := u
  obtain ⟨m,k⟩ := mem_Mstar.mp a
  exact ⟨_,h.translate m k,m.space μ⟩

theorem finite_tops (t : Torus G T) (h : Highest G D μ) : (tops G D (hSpace T μ)).Finite := by
  refine (t.finite_horizontal.image (hSpace T)).subset ?_
  intro F u
  obtain ⟨ν,v,e⟩ := translated_weight h u
  exact ⟨ν,v.occurs,e.symm⟩

theorem summand_orthogonal (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) (h : Highest G D μ) (u : F ∈ tops G D (hSpace T μ))
    (v : W ∈ tops G D (hSpace T μ)) (n : F ≠ W) : cyclic G F ≤ (cyclic G W)ᗮ := by
  obtain ⟨α,a,rfl⟩ := translated_weight h u
  obtain ⟨β,b,rfl⟩ := translated_weight h v
  exact cyclic_orthogonal t hg p r a b (fun e => n (congrArg (hSpace T) e))

theorem summand_permuted (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) (u : F ∈ tops G D E) (a : A ∈ operators G) :
    ∃ W ∈ tops G D E, push A (cyclic G F) = cyclic G W := by
  obtain ⟨B,b,C,c,rfl⟩ := t.factors hg p r a
  have k := (mem_Mstar.mp c).1.orthogonal
  refine ⟨_,translate_top c u,?_⟩
  rw [push_mul,push_cyclic (mem_K.mp k).1,cyclic_image b]

theorem summand_transitive (u : F ∈ tops G D E) (v : W ∈ tops G D E) :
    ∃ A ∈ operators (Mstar G D), push A (cyclic G F) = cyclic G W := by
  obtain ⟨A,a,e⟩ := top_transitive u v
  exact ⟨A,a,by rw [push_cyclic (mem_K.mp (mem_Mstar.mp a).1.orthogonal).1,e]⟩

end QINilpotent.PaperII.Orbit
