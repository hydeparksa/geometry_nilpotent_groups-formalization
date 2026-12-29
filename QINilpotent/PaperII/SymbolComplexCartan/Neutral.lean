module

public import QINilpotent.PaperII.SymbolComplexCartan.Generic
public import QINilpotent.PaperII.SymbolComplexRoot.Finite

/-! Matrix coefficients show that every generic Cartan direction has the prescribed centraliser. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {x y : L} {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {X B P : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {χ ψ : T →ₗ[ℝ] ℝ}
variable {Γ : ChamberC H (Axes (fullGroup H.horizontal) T U)}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}

theorem axis_neutral (H : Stratified e D i c) (c₀ : Chamber (fullGroup H.horizontal) Y)
    (s : CompactTorus (fullGroup H.horizontal) T U)
    (f : Spectrum (fun z => dv H (axisMap (fullGroup H.horizontal) T U z))) (Z)
    (h : ∀ j k, f.wt j Z = f.wt k Z → f.wt j = f.wt k)
    (X : Vec (V →L[ℝ] V)) (v : X ∈ semisimpleC (fullGroup H.horizontal))
    (p : comm V (axisMap (fullGroup H.horizontal) T U Z) X = 0) :
    X ∈ Submodule.span ℂ (range (axisMap (fullGroup H.horizontal) T U)) := by
  let a := axisMap (fullGroup H.horizontal) T U
  have coeff (t : Axes (fullGroup H.horizontal) T U) (j k) :
      f.basis.coord j (dv H (comm V (a t) X) (f.basis k)) =
        ((f.wt j t : ℂ) - (f.wt k t : ℂ)) * f.basis.coord j (dv H X (f.basis k)) := by
    have d := (diffV _).leibnizC (mem_algebra (closed_full H) (axis_mem s t))
      (mem_algebra (closed_full H) v) (f.basis k)
    change dv H (a t) (dv H X (f.basis k)) =
      dv H X (dv H (a t) (f.basis k)) + dv H (comm V (a t) X) (f.basis k) at d
    have e := congrArg (f.basis.coord j) d
    dsimp only [a] at e ⊢
    rw [f.eig k t,map_smul,f.coord j t,map_add,map_smul,smul_eq_mul] at e
    rw [sub_mul,eq_sub_iff_add_eq',e]
  apply central_complex c₀.torus s c₀.closed c₀.polar v
  intro t
  apply dv_injective H
  apply f.basis.ext
  intro k
  apply f.coord_ext
  intro j
  change f.basis.coord j (dv H (comm V (a t) X) (f.basis k)) = _
  rw [coeff,map_zero,LinearMap.zero_apply,map_zero]
  have z := coeff Z j k
  dsimp only [a] at z
  rw [p,map_zero,LinearMap.zero_apply,map_zero] at z
  rcases mul_eq_zero.mp z.symm with r|r
  · rw [h _ _ (Complex.ofReal_injective (sub_eq_zero.mp r)),sub_self,zero_mul]
  · rw [r,mul_zero]

theorem ChamberC.At.horizontal_difference {β : ι → ℝ} (f : Spectrum K.hor)
    (m : K.At β X') (v : X' ≠ 0) : ∃ j k, f.wt j - f.wt k = β := by
  obtain ⟨i,u⟩ : ∃ i, dv H X' (f.basis i) ≠ 0 := by
    by_contra! p
    exact v (dv_injective H (by rw [map_zero]; exact f.basis.ext p))
  obtain ⟨j,r⟩ : ∃ j, f.basis.coord j (dv H X' (f.basis i)) ≠ 0 := by
    by_contra! p
    exact u (f.coord_ext (fun j => by rw [p,map_zero]))
  have z := (m.shift (f.eig i)).pair (f.coord j) r
  exact ⟨j,i,by rw [← z]; abel⟩

end SymbolComplex

end QINilpotent.PaperII
