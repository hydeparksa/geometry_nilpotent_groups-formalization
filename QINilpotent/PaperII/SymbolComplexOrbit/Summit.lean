module

public import QINilpotent.PaperII.SymbolComplexOrbit.Principal

/-! The Hermitian pairing matches highest rows with vectors killed by positive root spaces. -/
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
    {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {A : L →L[ℝ] L} {X B P : V →L[ℝ] V}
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
variable {F A' Z W : V →L[ℝ] V}
variable {d : Aligned H Y U}
variable {η : Axes (fullGroup H.horizontal) T U → ℝ} {a : Adjusts d F}
variable {u₁ v₁ : Vec M} {l : Dual ℂ (Vec M)}

namespace ChamberC

theorem directional (h : K.Hermitian) {r : ℝ} (p : X' ∈ semisimpleC (fullGroup H.horizontal))
    (v : K.adj K.dir X' = (r : ℂ) • X') (S : Submodule ℂ (Vec (V →L[ℝ] V)))
    (m : ∀ γ Y, K.At γ Y → γ K.dir = r → Y ∈ S) : X' ∈ S := by
  let A := fun _ : Unit => K.adj K.dir
  have t : Diagonal A := by
    refine (hilbert V).diagonal (fun _ x y => ?_) (fun _ _ _ => rfl)
    rw [show (hilbert V).h (A () x) y = _ from comm_adj (K.axis K.dir) x y,h]
  obtain ⟨f⟩ := t.frame
  obtain ⟨P,b,d⟩ := f.mask (fun _ => r)
  have z : semisimpleC (fullGroup H.horizontal) ≤ S.comap P := by
    apply K.root_span
    intro Y y γ w
    have e : Eig A (fun _ => γ K.dir) Y := fun _ => w K.dir
    change P Y ∈ S
    by_cases q : γ K.dir = r
    · rw [q] at e
      rw [b e]
      exact m _ _ ⟨y,w⟩ q
    rw [d (fun a => q (congrFun a ())) e]
    exact S.zero_mem
  have k : P X' ∈ S := z p
  rwa [b (fun _ => v)] at k

structure Summit (K : ChamberC H ι) (R : Cohomology H n q M) (θ : ι → ℝ) (x : Vec M) : Prop where
  wt : Eig (K.modl R) θ x
  top : ∀ γ X, K.At γ X → 0 < γ K.dir → dm R X x = 0

theorem Summit.dual (p : PolarGroup (fullGroup H.horizontal)) (h : K.Hermitian)
    (t : K.Summit R θ u₁) (n : u₁ ≠ 0) : K.High R θ ((euclid M).h u₁) := by
  refine ⟨fun z => (euclid M).h_ne n (by rw [z,LinearMap.zero_apply]),?_,?_⟩
  · intro j x
    have y := dm_adj R (K.axis j) u₁ x
    rw [h,show dm R (K.axis j) u₁ = _ from t.wt j,RealPair.h_smul,
      Complex.conj_ofReal,LinearMap.smul_apply,smul_eq_mul] at y
    exact y.symm
  rintro X ⟨v,r,s,e⟩ w
  refine directional h v e (((euclid M).h u₁).comp ((dm R).flip w)).ker ?_
  intro γ Y m b
  change (euclid M).h u₁ (dm R Y w) = 0
  have k := t.top _ _ (m.star p h) (by rw [Pi.neg_apply,b];exact neg_pos.mpr s)
  have z := dm_adj R (starOp Y) u₁ w
  rwa [k,starOp_starOp,RealPair.h_zero,LinearMap.zero_apply,eq_comm] at z

theorem High.summit (p : PolarGroup (fullGroup H.horizontal)) (h : K.Hermitian)
    (t : K.High R θ ((euclid M).h u₁)) : K.Summit R θ u₁ := by
  constructor
  · intro j
    apply (euclid M).h_injective
    apply LinearMap.ext
    intro x
    rw [modl,dm_adj,h,RealPair.h_smul,Complex.conj_ofReal,LinearMap.smul_apply,smul_eq_mul]
    exact t.wt j x
  intro γ X a v
  apply (euclid M).h_injective
  apply LinearMap.ext
  intro x
  rw [dm_adj,RealPair.h_zero,LinearMap.zero_apply]
  exact t.top _ ((a.star p h).negative v) _

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
