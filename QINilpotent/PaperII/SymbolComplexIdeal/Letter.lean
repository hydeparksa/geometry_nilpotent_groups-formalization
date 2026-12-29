module

public import QINilpotent.PaperII.SymbolComplexIdeal.Abelian
public import QINilpotent.PaperII.SymbolComplexRoot.Mark
public import QINilpotent.PaperII.SymbolComplexOrder.Gap

/-! A lowering acting on a vector already in the horizontal kernel contributes nothing to the lifted functional. -/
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

noncomputable def testWord (e : ExpChart G L) (i : V →ₗ[ℝ] L) (x : Vec V)
    (ℓ : Dual ℂ (Vec (Chain L 1))) (j : ℕ) :=
  ((ℓ.comp point).comp (SymbolComplex.shift e (base i x) j)).comp (base i)

include f a e₀ in
theorem test_word_support (g : Eig K.hor ν v') (j : ℕ) (n : testWord e i r' ℓ j v' ≠ 0) :
    (j+2,μ-ν) = (q,q • μ - θ) := by
  have v : v' ≠ 0 := fun p => n (by rw [p,map_zero])
  have y := point_pure (shift_letter a e₀ (letter_first K μ g v) j)
  exact of_not_not fun t => n (f.off y t)

include f h r t a e₀ in
theorem test_word_lower (b : β ∈ K.positiveRoots) (m : K.At (-β) X') (v : Eig K.hor ν v')
    (z : ρ v' = 0) (j : ℕ) : testWord e i r' ℓ j (dv H X' v') = 0 := by
  by_contra n
  obtain ⟨d,k⟩ := Prod.mk.inj (test_word_support f a e₀ (m.shift v) j n)
  have w : q • μ - θ - (μ-ν) ∈ K.cone := by
    rw [← k,show μ-(ν + -β)-(μ-ν) = β by abel]
    exact AddSubmonoid.subset_closure b
  have v₀ : v' ≠ 0 := fun p => n (by rw [p,map_zero,map_zero])
  let x := base i r'
  have y := point_pure (shift_letter a e₀ (letter_first K μ v v₀) j)
  have q₀ := (cov_inc H ρ v').trans z
  have u := m.negative b.1
  have r₀ := f.lowered h r t w y
    (by rw [point_con,shift_cov q₀,zero_smul]) d.ge u
  rw [← point_action H (mem_algebra (closed_full H) m.1)] at r₀
  have a₀ := (f.abelian h).transport h u q₀ x j
  rw [← action_i H (mem_algebra (closed_full H) m.1)] at a₀
  exact n (a₀.symm.trans r₀)

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
