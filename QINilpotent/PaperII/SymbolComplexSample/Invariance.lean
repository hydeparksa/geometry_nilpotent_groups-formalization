module

public import QINilpotent.PaperII.SymbolComplexSample.Derivative

/-! The real orbit gives invariance under the entire complexified Lie algebra. -/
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
variable {I I' : Type*} {w : Dual ℂ (Vec (Chain L n))}
    {U : Chain L n →ₗ[ℝ] Bundle H} {r' : ℕ}
    (f : Basis I ℂ (Vec V)) (g : Basis I' ℂ (Vec (Chain L n)))

noncomputable def increments (H : Stratified e D i c) (r : ℕ)
    (ξ : Dual ℂ (Vec V)) (w : Dual ℂ (Vec (Chain L n))) (x : Vec (V →L[ℝ] V))
    (p : Words I I' r) := delta f g H ξ w p.2 p.1.val x

variable [Finite I] [Finite I']

theorem increments_mem (c : Covariant H U) (t : CharH H U ξ w)
    (m : X' ∈ algebraC (fullGroup H.horizontal)) (r : ℕ) :
    increments f g H r ξ w X' ∈ table f g ((act H).comp i) U r := by
  refine sub_induction (motive := fun Y => increments f g H r ξ w Y ∈
    table f g ((act H).comp i) U r) m ?_ ?_ ?_
  · intro X h
    let path := fun s => sample f g r (hrow ξ (flow X s)) (crow H w (flow X s))
    have d : CTangent path (increments f g H r ξ w (inc X)) :=
      CTangent.pi fun p => delta_deriv f g H h p.1.val p.2
    exact d.stationary _ (fun s => sample_mem f g (translate_char c t ((closed_full H).line h s)) _)
  · intro X Y h l
    have e : increments f g H r ξ w (X+Y) = increments f g H r ξ w X +
        increments f g H r ξ w Y := funext fun _ => map_add _ _ _
    rw [e]
    exact Submodule.add_mem _ h l
  intro a X h
  have e : increments f g H r ξ w (a • X) = a • increments f g H r ξ w X :=
    funext fun _ => map_smul _ _ _
  rw [e]
  exact Submodule.smul_mem _ _ h

include f g in
theorem negative_char (c : Covariant H U) (h : K.Highest μ ρ) (t : CharH H U ρ w)
    (m : K.Negative X') : CharH H U ρ (w.comp (dc H n X')) := by
  apply char_of_table f g
  intro r
  have e (l : List I) (j : I') :
      (l.map (ρ ∘ f)).prod * w (dc H n X' (g j)) = delta f g H ρ w j l X' := by
    induction l with
    | nil => rw [List.map_nil,List.prod_nil,one_mul]; rfl
    | cons a l ih =>
      rw [List.map_cons,List.prod_cons,Function.comp_apply,mul_assoc,ih,delta_cons,h.top _ m,
        zero_mul,zero_add]
  have z : sample f g r ρ (w.comp (dc H n X')) = increments f g H r ρ w X' :=
    funext fun p => e p.1.val p.2
  rw [z]
  exact increments_mem f g c t (mem_algebra (closed_full H) m.1) r

end SymbolComplex

end QINilpotent.PaperII
