module

public import QINilpotent.PaperII.SymbolComplexTop.Project
public import QINilpotent.PaperII.SymbolComplexGrading.Diagonal

/-! The highest component of the characteristic variety via infinitesimal orbit equations. -/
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
    {H : Stratified e D i c} {n j r q : ℕ}
    {x y : L} {C : Chain L n} {B : Chain L (n+1)}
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

theorem killed (h : K.Highest μ ρ) (c : Covariant H U) (t : CharH H U ρ w)
    (s : RowEig (K.ch n) θ w) (e₀ : ρ v' = 1) (m : Bound g U v' θ)
    (d : K.Negative X') : ∀ C, w (dc H n X' C) = 0 := by
  obtain ⟨f⟩ := K.diagonal.frame
  have z := negative_char f.basis g.basis c h t d
  suffices w.comp (dc H n X') = 0 from fun C => LinearMap.congr_fun this C
  apply g.test
  intro j
  by_contra b
  have r := m j ⟨_,_,z,e₀ ▸ one_ne_zero,b⟩
  obtain ⟨a,u,v⟩ := d.2
  let C := g.basis j
  have e := (diffC H n).leibnizC (K.in_alg K.dir) (mem_algebra (closed_full H) d.1) C
  change K.ch n K.dir (dc H n X' C) = dc H n X' (K.ch n K.dir C) +
    dc H n (comm V (K.axis K.dir) X') C at e
  have sv : K.ch n K.dir C = (g.wt j K.dir : ℂ) • C := g.eig j K.dir
  rw [sv,v,map_smul,map_smul,LinearMap.smul_apply,← add_smul] at e
  have eq := s K.dir (dc H n X' C)
  rw [e,map_smul,smul_eq_mul,← Complex.ofReal_add] at eq
  have q := Complex.ofReal_injective (mul_right_cancel₀ (show w (dc H n X' C) ≠ 0 from b) eq)
  linarith

theorem highest_character (a : Absolute H) (h : K.Highest μ ρ) (c : Covariant H U)
    (t : CharH H U ξ w) (p : ξ ≠ 0) (l : w ≠ 0) :
    ∃ θ z, CharH H U ρ z ∧ z ≠ 0 ∧ RowEig (K.ch n) θ z ∧
      ∀ X, K.Negative X → ∀ C, z (dc H n X C) = 0 := by
  obtain ⟨f⟩ := K.diagonal.frame
  obtain ⟨g⟩ := K.ch_spectrum n
  obtain ⟨v,q,r⟩ := h.unit
  have y : v ≠ 0 := by rintro rfl; rw [map_zero] at r; exact zero_ne_one r
  obtain ⟨j,⟨ξ',w',t',u,d⟩,b⟩ := maximal_seen g a c t y p l
  obtain ⟨z,s,k⟩ := component g w' (g.wt j)
  have e := project_char f g h a q r t' u b s k c
  have nz : z ≠ 0 := fun t => d ((k j rfl).symm.trans (by rw [t]; rfl))
  exact ⟨_,_,e,nz,s,fun _ => killed g h c e s r b⟩

end SymbolComplex

end QINilpotent.PaperII
