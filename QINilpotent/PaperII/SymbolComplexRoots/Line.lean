module

public import QINilpotent.PaperII.SymbolComplexRoots.Generation

/-! The regular top eigenvalue gives a single covector line, by cyclicity and irreducibility. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {x y : L} {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}

namespace ChamberC

theorem top_hit (a : Absolute H) (m : K.Maximal θ) (u : Eig K.hor θ u')
    (n : u' ≠ 0) {w : Dual ℂ (Vec V)}
    (z : ∀ X, K.Negative X → ∀ y, w (dv H X y) = 0) (h : w u' = 0) : w = 0 := by
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← generates a m u n]
  apply Submodule.span_le.mpr
  intro x e
  change Word K u' x at e
  cases e with
  | start => exact h
  | step t _ => exact z _ t _

theorem Spectrum_max (f : Spectrum K.hor) (h : ρ ≠ 0) :
    ∃ j, K.Maximal (f.wt j) := by
  have n : (Finset.univ : Finset (Fin (finrank ℂ (Vec V)))).Nonempty := by
    by_contra v
    exact h (f.test ρ fun j => (v ⟨j,Finset.mem_univ _⟩).elim)
  obtain ⟨j,_,e⟩ := Finset.exists_max_image _ (fun j => f.wt j K.dir) n
  refine ⟨j,fun σ ⟨x,n,s⟩ => ?_⟩
  have t : ∃ k, f.basis.coord k x ≠ 0 := by
    by_contra! p
    exact n (f.coord_ext (fun k => by rw [p,map_zero]))
  obtain ⟨k,v⟩ := t
  rw [s.pair (f.coord k) v]
  exact e k (Finset.mem_univ _)

theorem Highest.maximal (h : K.Highest μ ρ) (a : Absolute H) : K.Maximal μ := by
  obtain ⟨f⟩ := K.diagonal.frame
  obtain ⟨j,m⟩ := Spectrum_max (K := K) f h.ne
  have v : ρ (f.basis j) ≠ 0 := fun p =>
    h.ne (top_hit a m (f.eig j) (f.basis.ne_zero _) h.top p)
  rwa [← (f.eig j).pair h.wt v]

theorem Highest.unit (h : K.Highest μ ρ) :
    ∃ x, Eig K.hor μ x ∧ ρ x = 1 := by
  obtain ⟨f⟩ := K.diagonal.frame
  have n : ∃ j, ρ (f.basis j) ≠ 0 := by
    by_contra! p
    exact h.ne (f.test _ p)
  obtain ⟨j,u⟩ := n
  refine ⟨(ρ (f.basis j))⁻¹ • f.basis j,?_,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ u]⟩
  intro t
  rw [map_smul,show K.hor t (f.basis j) = _ from f.eig j t,(f.eig j).pair h.wt u,smul_comm]

theorem Highest.support (h : K.Highest μ ρ) (a : Absolute H)
    (u : Eig K.hor θ u') (n : u' ≠ 0) (e : θ K.dir = μ K.dir) : ρ u' ≠ 0 := by
  have m : K.Maximal θ := fun σ s => (h.maximal a _ s).trans_eq e.symm
  exact fun z => h.ne (top_hit a m u n h.top z)

theorem Highest.line (h : K.Highest μ ρ) (a : Absolute H) (u : Eig K.hor μ u') (e : ρ u' = 1)
    (v : Eig K.hor θ v') (t : θ K.dir = μ K.dir) : ρ v' • u' = v' := by
  by_cases n : v' = 0
  · rw [n,map_zero,zero_smul]
  obtain rfl : θ = μ := v.pair h.wt (h.support a v n t)
  have w : Eig K.hor θ (ρ v' • u' - v') := by
    intro t
    rw [map_sub,map_smul,u t,v t,smul_sub,smul_comm]
  exact sub_eq_zero.mp (of_not_not fun z => h.support a w z rfl
    (by rw [map_sub,map_smul,e,smul_eq_mul,mul_one,sub_self]))

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
