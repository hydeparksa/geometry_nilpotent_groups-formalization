module

public import QINilpotent.PaperII.SymbolComplexRoots.Adjoint

/-! A top horizontal weight vector generates under the negative root spaces alone. -/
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

def Maximal (K : ChamberC H ι) (θ : ι → ℝ) :=
  ∀ σ, K.wt σ → σ K.dir ≤ θ K.dir

theorem shift (m : X' ∈ semisimpleC (fullGroup H.horizontal))
    (p : Eig K.adj σ X') (v : Eig K.hor θ u') : Eig K.hor (θ+σ) (dv H X' u') := by
  intro t
  have b := (diffV _).leibnizC (K.in_alg t) (mem_algebra (closed_full H) m) u'
  change K.hor t (dv H X' u') = dv H X' (K.hor t u') + dv H (K.adj t X') u' at b
  rw [b,v t,p t,map_smul,map_smul,LinearMap.smul_apply,← add_smul,Pi.add_apply,Complex.ofReal_add]

inductive Word (K : ChamberC H ι) (x : Vec V) : Vec V → Prop
  | start : Word K x x
  | step {Z y} : K.Negative Z → Word K x y → Word K x (dv H Z y)

noncomputable def down (K : ChamberC H ι) (x : Vec V) :=
  Submodule.span ℂ {u | Word K x u}

theorem lower (s : K.Negative X') (m : v' ∈ K.down u') : dv H X' v' ∈ K.down u' := by
  suffices K.down u' ≤ (K.down u').comap (dv H X') from this m
  exact Submodule.span_le.mpr fun _ h => Submodule.subset_span (Word.step s h)

theorem top_action (m : K.Maximal θ) (u : Eig K.hor θ u')
    (s : X' ∈ semisimpleC (fullGroup H.horizontal)) : dv H X' u' ∈ K.down u' := by
  let S := (K.down u').comap ((dv H).flip u')
  suffices semisimpleC (fullGroup H.horizontal) ≤ S from this s
  apply K.root_span
  intro X x σ t
  have b : u' ∈ K.down u' := Submodule.subset_span Word.start
  change dv H X u' ∈ K.down u'
  rcases lt_trichotomy (σ K.dir) 0 with p|p|p
  · exact lower ⟨x,_,p,t K.dir⟩ b
  · have l : X ∈ Submodule.span ℂ (range K.axis) :=
      K.neutral X x (by rw [show comm V (K.axis K.dir) X = _ from t K.dir,p,
        Complex.ofReal_zero,zero_smul])
    suffices Submodule.span ℂ (range K.axis) ≤ S from this l
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    change K.hor y u' ∈ K.down u'
    rw [u y]
    exact Submodule.smul_mem _ _ b
  have z : dv H X u' = 0 := by
    by_contra v
    exact (m _ ⟨_,v,shift x t u⟩).not_gt (lt_add_of_pos_right _ p)
  rw [z]
  exact Submodule.zero_mem _

theorem generates (a : Absolute H) (m : K.Maximal θ) (u : Eig K.hor θ u')
    (n : u' ≠ 0) : K.down u' = ⊤ := by
  have t {z} (h : Word K u' z) : ∀ X ∈ semisimpleC (fullGroup H.horizontal),
      dv H X z ∈ K.down u' := by
    induction h with
    | start => exact fun _ s => top_action m u s
    | @step Z y s _ p =>
      intro X x
      rw [show dv H X (dv H Z y) = _ from (diffV _).leibnizC
        (mem_algebra (closed_full H) x) (mem_algebra (closed_full H) s.1) y]
      exact Submodule.add_mem _ (lower s (p _ x)) (p _ (semi_br (closed_full H) x s.1))
  have b : K.down u' ≠ ⊥ := fun h =>
    n ((Submodule.mem_bot ℂ).mp (h ▸ (show u' ∈ K.down u' from Submodule.subset_span Word.start)))
  refine (a _ ?_).resolve_left b
  intro X x v z
  suffices K.down u' ≤ (K.down u').comap (dv H X) from this z
  exact Submodule.span_le.mpr fun _ y => t y _ x

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
