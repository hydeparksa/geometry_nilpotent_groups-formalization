module

public import QINilpotent.PaperII.SymbolLossLie.Read

/-! The first failure of descent gives a linear map on homogeneous homology. -/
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
variable {M : Type uv} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}
    {C₁ : Chain L 1} {C₃ : Chain L 3}
    {ξ : L →L[ℝ] ℝ}
variable {W : Type*} [LieRing W] [LieAlgebra ℝ W] [FiniteDimensional ℝ W]
    {f : V →ₗ[ℝ] W} {F : L →ₗ[ℝ] W} {A : End ℝ W}
variable (g : Generated (fullGroup H.horizontal) Y μ)

omit [FiniteDimensional ℝ V] in
theorem Approx.triple (p : Approx H f q F) (z : L)
    (u : x ∈ stratum e i j) (v : y ∈ stratum e i k) (w : z ∈ stratum e i n)
    (h : q = j+1+(k+1+(n+1))) :
    read F (boundaryMap H 2 (insertAt 2 x (pair y z))) = 0 := by
  apply (Module.evalEquiv ℝ W).injective
  apply LinearMap.ext
  intro l
  change l (read F (boundaryMap H 2 (insertAt 2 x (pair y z)))) = l 0
  rw [map_zero,read_apply,boundary_apply]
  change ce e (bracketForm F l) ![x,y,z] = 0
  rw [ce_apply H,terms,Fin.sum_univ_two,
    show Finset.Ici (0 : Fin 2) = Finset.univ by decide,Fin.sum_univ_two,
    show Finset.Ici (1 : Fin 2) = {1} by decide,Finset.sum_singleton]
  change -(((-1:ℤ)^0 • l ⁅F (e.ad x y),F z⁆ + (-1:ℤ)^1 • l ⁅F (e.ad x z),F y⁆) +
    (-1:ℤ)^2 • l ⁅F (e.ad y z),F x⁆) = 0
  rw [p.bracket u v (by omega),p.bracket u w (by omega),p.bracket v w (by omega)]
  rw [← lie_skew ⁅F x,F z⁆,← lie_skew ⁅F y,F z⁆,leibniz_lie (F x) (F y) (F z)]
  simp only [map_add,map_neg]
  norm_num

include g

theorem weighted (b : chainWeight e D q C) (E : Submodule ℝ (Chain L n))
    (h : ∀ δ A, Pure H μ q δ A → A ∈ E) : C ∈ E := by
  obtain ⟨f⟩ := SymbolTest.frame g
  let J := E.comap (cut H n q)
  have m : C ∈ J := by
    refine pure_induction f (motive := fun B => B ∈ J) C ?_ J.zero_mem
      (fun _ _ => J.add_mem) (fun r _ => J.smul_mem r)
    intro k δ A p
    change cut H n q A ∈ E
    by_cases v : k = q
    · subst k
      rw [cut_on H p.1]
      exact h δ A p
    rw [cut_off H p.1 v]
    exact E.zero_mem
  change cut H n q C ∈ E at m
  rwa [cut_on H b] at m

theorem Approx.boundaries (p : Approx H f q F) (h : B₂ ∈ boundaries H 1 q) :
    read F B₂ = 0 := by
  obtain ⟨C,b,rfl⟩ := boundaries_iff.mp h
  let E := ((read F).comp (boundaryMap H 2)).ker
  change C ∈ E
  refine weighted g b E ?_
  intro δ B t
  refine atom_three g t E ?_
  intro j κ x k ν y l θ z u v w m _
  exact p.triple z (u.letter g).1 (v.letter g).1 (w.letter g).1 m

def Factors (R : Cohomology H 1 q M) (F : L →ₗ[ℝ] W) (P : M →ₗ[ℝ] W) :=
  ∀ C, P (R.cls C) = read F C.val

theorem Approx.factor (p : Approx H f q F) (R : Cohomology H 1 q M) :
    ∃ P : M →ₗ[ℝ] W, Factors R F P := by
  apply factor_add (g := (read F).comp (cycles e D 1 q).subtype) (f := R.cls)
  intro C h
  exact p.boundaries g ((R.kernel C).mp h)

end SymbolLoss

end QINilpotent.PaperII
