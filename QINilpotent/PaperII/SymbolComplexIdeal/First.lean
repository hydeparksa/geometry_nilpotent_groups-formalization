module

public import QINilpotent.PaperII.SymbolComplexIdeal.Letter
public import QINilpotent.PaperII.SymbolComplexIdeal.Generate

/-! A nonzero contribution must come from a single lowering. A decomposable root gives a commutator of two such lowerings and hence vanishes. -/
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
    {H : Stratified e D i c} {n j k q : ℕ}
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
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H 1 q M}
variable {S : Submodule ℂ (M →ₗ[ℝ] ℂ)} {P : Gauge H 1} {l : Dual ℂ (Vec M)}
variable {C₀ : Vec (Chain L 0)} {C₁ : Vec (Chain L 1)} {B₂ : Vec (Chain L 2)}
    {C₃ : Vec (Chain L 3)}
variable {ℓ : Dual ℂ (Vec (Chain L 1))}
namespace ChamberC
variable {β γ : ι → ℝ} {Z' : Vec (V →L[ℝ] V)}
    {r' : Vec V} (f : Divides R P K μ ρ θ l ℓ)
    (h : K.Highest μ ρ) (r : K.High R θ l) (t : K.NoHigher μ 1 q (q • μ - θ))
    (p : PolarGroup (fullGroup H.horizontal)) (her : K.Hermitian)
    (a : Eig K.hor μ r') (e₀ : ρ r' = 1)

include f h r t p her a e₀

theorem test_word_first (abs : Absolute H) (b : β ∈ K.positiveRoots) (m : K.At (-β) X')
    (j : ℕ) (n : testWord e i r' ℓ j (dv H X' r') ≠ 0) :
    K.Simple (q • μ - θ) ∧ K.Mark μ (q • μ - θ) := by
  have v : dv H X' r' ≠ 0 := fun p => n (by rw [p,map_zero])
  have s := (Prod.mk.inj (test_word_support f a e₀ (m.shift a) j n)).2
  rw [← s,show μ-(μ + -β) = β by abel]
  refine ⟨⟨b,?_⟩,m.mark p her b.1 (h.maximal abs) a v⟩
  intro γ y δ z k
  have x : X' ≠ 0 := fun t => v (by rw [t,map_zero,LinearMap.zero_apply])
  obtain ⟨Y,Z,u,w,d⟩ := m.split p her b.1 x y z k
  have n₀ := test_word_lower f h r t a e₀ y u (w.shift a) (h.top Z (w.negative z.1) r') j
  have n₁ := test_word_lower f h r t a e₀ z w (u.shift a) (h.top Y (u.negative y.1) r') j
  have k₀ := (diffV _).leibnizC (mem_algebra (closed_full H) u.1)
    (mem_algebra (closed_full H) w.1) r'
  change dv H Y (dv H Z r') = dv H Z (dv H Y r') + dv H (comm V Y Z) r' at k₀
  apply n
  rw [d,← sub_eq_of_eq_add' k₀,map_sub,n₀,n₁,sub_self]

theorem test_word (abs : Absolute H) (j : ℕ)
    (v : ¬ (K.Simple (q • μ - θ) ∧ K.Mark μ (q • μ - θ))) (y : Vec V) :
    testWord e i r' ℓ j y = ρ y * testWord e i r' ℓ j r' := by
  let L := testWord e i r' ℓ j
  let S := (L - L r' • ρ).ker
  have d (z : Vec V) : z ∈ S ↔ L z = ρ z * L r' := by
    rw [show S = _ from rfl,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
      smul_eq_mul,sub_eq_zero,mul_comm]
  apply (d y).mp
  have k : r' ≠ 0 := fun z => one_ne_zero (e₀.symm.trans (by rw [z,map_zero]))
  suffices K.words μ r' ≤ S from this ((words_span abs (h.maximal abs) a k).symm ▸ Submodule.mem_top)
  apply Submodule.span_le.mpr
  rintro z ⟨ν,u⟩
  apply (d z).mpr
  cases u with
  | start => rw [e₀,one_mul]
  | @step κ w β X g b m =>
    rw [h.top _ (m.negative b.1),zero_mul]
    cases g with
    | start => exact of_not_not fun n => v (test_word_first f h r t p her a e₀ abs b m j n)
    | @step σ u γ Y r₁ q₁ y₁ =>
      exact test_word_lower f h r t a e₀ b m (y₁.shift (r₁.eig a))
        (h.top _ (y₁.negative q₁.1) _) j

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
