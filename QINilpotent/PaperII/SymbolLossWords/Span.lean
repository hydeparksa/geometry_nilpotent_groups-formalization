module

public import QINilpotent.PaperII.SymbolLossWords.Atom

/-! Spanning statements for chains of degrees one to three, retaining the Carnot degree and loss. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolLoss
open SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {b₁ : V ≃ₗ[ℝ] V} {A₁ : L →L[ℝ] L}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}
    {C₁ : Chain L 1} {C₃ : Chain L 3}
    {ξ : L →L[ℝ] ℝ}
variable (g : Generated (fullGroup H.horizontal) Y μ)

def points (H : Stratified e D i c) (Y : T) (μ : T →ₗ[ℝ] ℝ) :=
  {z : Chain L 1 | ∃ x ∈ atoms H Y μ, point x = z}

def pairs (H : Stratified e D i c) (Y : T) (μ : T →ₗ[ℝ] ℝ) :=
  {z : Chain L 2 | ∃ x ∈ atoms H Y μ, ∃ y ∈ atoms H Y μ, pair x y = z}

include g

theorem points_span : Submodule.span ℝ (points H Y μ) = ⊤ := by
  apply top_unique
  rw [← part_top]
  refine part_generate (atoms_span g).ge ?_
  intro x h C m
  suffices part (⊤ : Submodule ℝ L) 0 ≤
      (Submodule.span ℝ (points H Y μ)).comap (insertAt 0 x) from this m
  apply part_le
  intro v _
  rw [show v = ![] from funext fun j => j.elim0]
  exact Submodule.subset_span ⟨_,h,rfl⟩

theorem pairs_span : Submodule.span ℝ (pairs H Y μ) = ⊤ := by
  apply top_unique
  rw [← part_top]
  refine part_generate (atoms_span g).ge ?_
  intro x h C _
  suffices Submodule.span ℝ (points H Y μ) ≤
      (Submodule.span ℝ (pairs H Y μ)).comap (insertAt 1 x) by
    rw [points_span g] at this
    exact this Submodule.mem_top
  refine Submodule.span_le.mpr ?_
  rintro z ⟨y,m,rfl⟩
  exact Submodule.subset_span ⟨_,h,_,m,rfl⟩

theorem atom_one (t : Pure H μ q δ C₁) (E : Submodule ℝ (Chain L 1))
    (h : ∀ ⦃j κ x⦄, Atom H Y μ j κ x → q = j+1 → δ = κ → point x ∈ E) :
    C₁ ∈ E := by
  refine homogeneous_span t E _ (points_span g) ?_
  rintro C ⟨x,⟨j,κ,b⟩,rfl⟩
  exact ⟨_,_,point_letter (b.letter g),fun e => h b (Prod.mk.inj e).1 (Prod.mk.inj e).2⟩

theorem atom_two (t : Pure H μ q δ B₂) (E : Submodule ℝ (Chain L 2))
    (h : ∀ ⦃j κ x k ν y⦄, Atom H Y μ j κ x → Atom H Y μ k ν y →
      q = j+1+(k+1) → δ = κ+ν → pair x y ∈ E) :
    B₂ ∈ E := by
  refine homogeneous_span t E _ (pairs_span g) ?_
  rintro C ⟨x,⟨j,κ,b⟩,y,⟨k,ν,d⟩,rfl⟩
  exact ⟨_,_,(point_letter (d.letter g)).insert (b.letter g),
    fun e => h b d (Prod.mk.inj e).1 (Prod.mk.inj e).2⟩

theorem atom_three (t : Pure H μ q δ C₃) (E : Submodule ℝ (Chain L 3))
    (h : ∀ ⦃j κ x k ν y l θ z⦄, Atom H Y μ j κ x → Atom H Y μ k ν y → Atom H Y μ l θ z →
      q = j+1+(k+1+(l+1)) → δ = κ+(ν+θ) → insertAt 2 x (pair y z) ∈ E) :
    C₃ ∈ E := by
  let B := {z : Chain L 3 | ∃ x ∈ atoms H Y μ,
    ∃ B ∈ pairs H Y μ, insertAt 2 x B = z}
  have b : Submodule.span ℝ B = ⊤ := by
    apply top_unique
    rw [← part_top]
    refine part_generate (atoms_span g).ge ?_
    intro x h C _
    suffices Submodule.span ℝ (pairs H Y μ) ≤
        (Submodule.span ℝ B).comap (insertAt 2 x) by
      rw [pairs_span g] at this
      exact this Submodule.mem_top
    exact Submodule.span_le.mpr fun z m => Submodule.subset_span ⟨_,h,_,m,rfl⟩
  refine homogeneous_span t E B b ?_
  rintro C ⟨x,⟨j,κ,a⟩,_,⟨y,⟨k,ν,d⟩,z,⟨l,θ,u⟩,rfl⟩,rfl⟩
  exact ⟨_,_,((point_letter (u.letter g)).insert (d.letter g)).insert (a.letter g),
    fun e => h a d u (Prod.mk.inj e).1 (Prod.mk.inj e).2⟩

end SymbolLoss

end QINilpotent.PaperII
