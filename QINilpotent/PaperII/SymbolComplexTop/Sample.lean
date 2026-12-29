module

public import QINilpotent.PaperII.SymbolComplexSample.Weight
public import QINilpotent.PaperII.SymbolComplexRoots.Line

/-! At the largest total weight each horizontal factor lies on the top line. -/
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
    {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
variable {w : Dual ℂ (Vec (Chain L n))} {U : Chain L n →ₗ[ℝ] Bundle H}
    (f : Spectrum K.hor) (g : Spectrum (K.ch n))

variable (h : K.Highest μ ρ) (a : Absolute H)
include h a in
theorem dominant_sum (l : List (Ix V)) :
    (l.map f.wt).sum K.dir ≤ l.length • μ K.dir := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,Pi.add_apply,List.length_cons,succ_nsmul,add_comm]
    exact add_le_add ih (h.maximal a _ ⟨_,f.basis.ne_zero _,f.eig _⟩)

include h a in
theorem tight_sum (u : Eig K.hor μ v') (e : ρ v' = 1) (ξ : Dual ℂ (Vec V))
    (l : List (Ix V)) (z : (l.map f.wt).sum K.dir = l.length • μ K.dir) :
    (l.map f.wt).sum = l.length • μ ∧
      (l.map (ξ ∘ f.basis)).prod = (l.map ((ξ v' • ρ) ∘ f.basis)).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,Pi.add_apply,List.length_cons,succ_nsmul] at z
    have d := dominant_sum f h a l
    have p := h.maximal a _ ⟨_,f.basis.ne_zero i,f.eig i⟩
    have r : f.wt i K.dir = μ K.dir := by linarith
    have s := (f.eig i).pair h.wt (h.support a (f.eig i) (f.basis.ne_zero _) r)
    obtain ⟨j,k⟩ := ih (by linarith)
    refine ⟨?_,?_⟩
    · rw [List.map_cons,List.sum_cons,j,s,List.length_cons,succ_nsmul,add_comm]
    have w : ξ (f.basis i) = (ξ v' • ρ) (f.basis i) := by
      exact (congrArg ξ (h.line a u e (f.eig i) r)).symm.trans
        (by rw [map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm])
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,k,Function.comp_apply,w]
    rfl

theorem top_cost (t : RowEig K.hor μ ξ) (l : List (Ix V))
    (e : (l.map (ξ ∘ f.basis)).prod ≠ 0) : (l.map f.wt).sum = l.length • μ := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,Function.comp_apply] at e
    rw [List.map_cons,List.sum_cons,(f.eig i).pair t (left_ne_zero_of_mul e),
      ih (right_ne_zero_of_mul e),List.length_cons,succ_nsmul,add_comm]

theorem top_sample (t : RowEig K.hor μ ξ) (s : RowEig (K.ch n) θ w)
    (p : Words (Ix V) (Ix (Chain L n)) r) (e : sample f.basis g.basis r ξ w p ≠ 0) :
    cost f g p = r • μ + θ := by
  unfold sample at e
  rw [cost,top_cost f t _ (left_ne_zero_of_mul e),p.1.property,
    (g.eig _).pair s (right_ne_zero_of_mul e)]

end SymbolComplex

end QINilpotent.PaperII
