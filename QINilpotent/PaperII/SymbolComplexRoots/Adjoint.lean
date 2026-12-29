module

public import QINilpotent.PaperII.SymbolComplexRoots.Data
public import QINilpotent.PaperII.SymbolComplexWeights.Coordinates

/-! The simultaneous root spaces span. Matrix coefficients in a horizontal weight basis separate the complexified endomorphisms. -/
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

theorem semi_br (h : ClosedGroup G₀) (a : X' ∈ semisimpleC G₀) (b : Y' ∈ semisimpleC G₀) :
    comm V X' Y' ∈ semisimpleC G₀ :=
  mem_map₂ (b := br) (fun _ _ x y => (closed_alg h).ideal.closed x y) a b

theorem dv_injective (H : Stratified e D i c) : Function.Injective (dv H) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro X h
  have t (v : V) : inc (re X v) + Complex.I • inc (im X v) = 0 := by
    have d := LinearMap.congr_fun (LinearMap.mem_ker.mp h) (inc v)
    change dv H X (inc v) = 0 at d
    rwa [← expansion X,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,dv_inc,dv_inc,
      base_inc,base_inc,ContinuousLinearMap.coe_coe,ContinuousLinearMap.coe_coe] at d
  rw [Submodule.mem_bot]
  apply coordinates
  · apply ContinuousLinearMap.ext
    intro v
    simpa only [map_zero,map_add,re_inc,re_smul,Complex.I_re,zero_smul,add_zero] using! congrArg re (t v)
  · apply ContinuousLinearMap.ext
    intro v
    simpa only [map_zero,map_add,im_inc,im_smul,Complex.I_im,one_smul,zero_add] using! congrArg im (t v)

theorem ChamberC.root_span (K : ChamberC H ι) (U : Submodule ℂ (Vec (V →L[ℝ] V)))
    (h : ∀ X ∈ semisimpleC (fullGroup H.horizontal), ∀ σ, Eig K.adj σ X → X ∈ U) :
    semisimpleC (fullGroup H.horizontal) ≤ U := by
  obtain ⟨f⟩ := K.diagonal.frame
  let I := Fin (finrank ℂ (Vec V))
  let b : I × I → Dual ℂ (Vec (V →L[ℝ] V)) :=
    fun p => (f.basis.coord p.1).comp ((dv H).flip (f.basis p.2))
  refine spectral_span K.adj _ b (fun p => f.wt p.1 - f.wt p.2) ?_ ?_ ?_ U h
  · intro X Y e
    apply dv_injective H
    apply f.basis.ext
    intro j
    exact f.coord_ext (fun k => e (k,j))
  · exact fun t _ a => semi_br (closed_full H) (K.mem t) a
  intro j t x a
  have d := (diffV _).leibnizC (K.in_alg t) (mem_algebra (closed_full H) a) (f.basis j.2)
  change K.hor t (dv H x (f.basis j.2)) =
    dv H x (K.hor t (f.basis j.2)) + dv H (K.adj t x) (f.basis j.2) at d
  have e := congrArg (f.basis.coord j.1) d
  change (f.basis.coord j.1) (dv H (K.adj t x) (f.basis j.2)) =
    ((f.wt j.1 - f.wt j.2) t : ℂ) * (f.basis.coord j.1) (dv H x (f.basis j.2))
  rw [f.eig j.2 t,map_smul,f.coord j.1 t,map_add,map_smul,smul_eq_mul] at e
  rw [Pi.sub_apply,Complex.ofReal_sub,sub_mul,eq_sub_iff_add_eq',e]

end SymbolComplex

end QINilpotent.PaperII
