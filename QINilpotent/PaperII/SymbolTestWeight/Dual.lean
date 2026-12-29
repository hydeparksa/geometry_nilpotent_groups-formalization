module

public import QINilpotent.PaperII.SymbolTestWeight.Carnot

/-! Inserting or contracting a basis vector changes both weights by the
weight of that vector. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}

theorem Pure.insert (b : Pure H μ j δ C) (a : Letter H μ k κ x) :
    Pure H μ (k+1+j) (κ+δ) (insertAt n x C) := by
  refine ⟨inserted_weight H a.1 b.1,fun Z => ?_⟩
  rw [push_insert,a.2,b.2,insert_scale,map_smul,smul_smul,← Real.exp_add,LinearMap.add_apply]
  congr 2
  ring

namespace Frame

variable (f : Frame H Y μ) (l : Fin (finrank ℝ L))

noncomputable def dual := (f.basis.coord l).toContinuousLinearMap

theorem dual_eigen (A : L →L[ℝ] L) (r : Fin (finrank ℝ L) → ℝ)
    (h : ∀ l, A (f.basis l) = r l • f.basis l) :
    (f.dual l).comp A = r l • f.dual l := by
  apply LinearMap.toContinuousLinearMap.symm.injective
  apply f.basis.ext
  intro m
  change f.dual l (A (f.basis m)) = r l • f.dual l (f.basis m)
  rw [h,map_smul]
  by_cases a : l = m
  · rw [a]
  change r m • (f.basis.repr (f.basis m) l) = r l • (f.basis.repr (f.basis m) l)
  simp [a]

theorem dual_scale (r : ℝ) (hr : 0 < r) :
    (f.dual l).comp (D.linear e r) = r^(f.level l+1) • f.dual l :=
  f.dual_eigen l _ (fun m => r^(f.level m+1)) (fun m => H.weight (f.letter m).1 hr)

theorem dual_torus (Z : T) : (f.dual l).comp (toral H μ Z) =
    Real.exp (-f.loss l Z) • f.dual l :=
  f.dual_eigen l _ (fun m => Real.exp (-f.loss m Z)) (fun m => (f.letter m).2 Z)

theorem cap_pure (b : Pure H μ j δ B) (h : cap (f.dual l) n B ≠ 0) :
    ∃ k, j = f.level l + 1 + k ∧ Pure H μ k (δ-f.loss l) (cap (f.dual l) n B) := by
  obtain ⟨k,s,t⟩ := cap_weight H b.1 (f.dual_scale l) h
  refine ⟨k,s,t,fun Z => ?_⟩
  have eq := cap_natural (toral H μ Z) (f.dual l) B
  rw [f.dual_torus l Z,cap_scale,map_smul,b.2 Z,map_smul] at eq
  apply smul_right_injective _ (Real.exp_ne_zero (-f.loss l Z))
  dsimp only
  rw [← eq,smul_smul,← Real.exp_add,LinearMap.sub_apply]
  congr 2
  ring

end Frame

end SymbolTest

end QINilpotent.PaperII
