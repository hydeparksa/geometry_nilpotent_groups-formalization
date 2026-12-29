module

public import QINilpotent.PaperII.SymbolLossLie.Jacobi

/-! Differentiate scalar components, so that the target needs no chosen norm. -/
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

def Jet (A : End ℝ W) (p : ℝ → W) :=
  ∀ l : Dual ℝ W, HasDerivAt (fun t => l (p t)) (l (A (p 0))) 0

variable {p r₀ : ℝ → W}

omit [FiniteDimensional ℝ W] in
theorem Jet.add (a : Jet A p) (b : Jet A r₀) : Jet A (fun t => p t + r₀ t) := by
  intro l
  simp only [map_add]
  exact (a l).add (b l)

omit [FiniteDimensional ℝ W] in
theorem Jet.smul (a : Jet A p) (x : ℝ) : Jet A (fun t => x • p t) := by
  intro l
  simp only [map_smul]
  exact (a l).const_smul x

omit [FiniteDimensional ℝ W] in
theorem Jet.zero (A : End ℝ W) : Jet A (fun _ => 0) := by
  intro l
  simp only [map_zero]
  exact hasDerivAt_const _ _

omit [FiniteDimensional ℝ W] in
noncomputable def jets {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : End ℝ W) (u : ℝ → E →ₗ[ℝ] W) : Submodule ℝ E where
  carrier := {x | Jet A (fun t => u t x)}
  zero_mem' := by simp only [Set.mem_ofPred,map_zero]; exact Jet.zero A
  add_mem' := by
    intro x y a b
    simp only [Set.mem_ofPred,map_add] at *
    exact a.add b
  smul_mem' := by
    intro r x a
    simp only [Set.mem_ofPred,map_smul] at *
    exact a.smul r

omit [FiniteDimensional ℝ V] in
theorem Jet.bracket (a : Jet A p) (b : Jet A r₀) (d : Acts f X A) :
    Jet A (fun t => ⁅p t,r₀ t⁆) := by
  intro l
  let e := Module.finBasis ℝ W
  let m := fun j => l.comp (LieAlgebra.ad ℝ W (e j))
  have s (u v : W) : l ⁅u,v⁆ = ∑ j, e.coord j u * m j v := by
    calc
      l ⁅u,v⁆ = l ⁅∑ j, (e.repr u) j • e j,v⁆ := by rw [e.sum_repr]
      _ = _ := by
        rw [sum_lie,map_sum]
        simp only [smul_lie,map_smul]
        rfl
  rw [d.1,map_add,s,s,← Finset.sum_add_distrib]
  simp_rw [s]
  exact HasDerivAt.fun_sum fun j _ => (a (e.coord j)).fun_mul (b (m j))

end SymbolLoss

end QINilpotent.PaperII
