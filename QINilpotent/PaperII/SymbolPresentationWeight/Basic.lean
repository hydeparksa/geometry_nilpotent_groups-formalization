module

public import QINilpotent.PaperII.SymbolPresentationHopf.Action

/-! Weights and highest vectors defined directly by the free derivations on generating relations. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Presentation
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
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H 1 q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {χ ψ : T →ₗ[ℝ] ℝ}
variable {Γ : ChamberC H (Axes (fullGroup H.horizontal) T U)}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}
variable {F A' Z W : V →L[ℝ] V}
variable {d : Aligned H Y U}
variable {η : Axes (fullGroup H.horizontal) T U → ℝ} {a : Adjusts d F}
variable {u₁ v₁ : Vec M} {l : Dual ℂ (Vec M)}
open Stratified
variable {f g z : Free (Vec V)} {P₁ : Gauge H 1} {B₂ : Vec (Chain L 2)} {C₃ : Vec (Chain L 3)}

noncomputable abbrev axis (K : ChamberC H ι) (q : ℕ) (t : ι) :=
  relAction H q (K.in_alg t)

def HasWeight (K : ChamberC H ι) (q : ℕ) (θ : ι → ℝ) :=
  ∃ x ≠ 0, Eig (axis K q) θ x

def Highest (K : ChamberC H ι) (q : ℕ) (θ : ι → ℝ) :=
  θ ≠ 0 ∧ ∃ x ≠ 0, Eig (axis K q) θ x ∧
    ∀ γ X, ∀ h : K.At γ X, 0 < γ K.dir → relAction H q (mem_algebra (closed_full H) h.1) x = 0

def NoHigher (K : ChamberC H ι) (μ : ι → ℝ) (q : ℕ) (δ : ι → ℝ) :=
  ∀ ⦃j⦄, q < j → ∀ ⦃σ⦄, δ - (j • μ - σ) ∈ K.cone → ¬ HasWeight K j σ

theorem Highest.weight (v : Highest K q θ) : HasWeight K q θ :=
  let ⟨x,p,t,_⟩ := v.2
  ⟨x,p,t⟩

theorem weight_iff_class (p : PolarGroup (fullGroup H.horizontal)) :
    HasWeight K q (label q μ δ) ↔ K.Occurs μ 1 q δ := by
  obtain ⟨M,ng,ip,fd,⟨R⟩⟩ := cohomology p 1 q
  obtain ⟨P⟩ := projection p (kernel_stable H 1)
  rw [weight_iff R P]
  constructor
  · rintro ⟨x,n,t⟩
    exact ⟨_,(map_ne_zero_iff _ (hopf K R P).injective).mpr n,
      t.image (hopf K R P).toLinearMap (fun j => hopf_action K R P (K.in_alg j))⟩
  rintro ⟨x,n,t⟩
  exact ⟨_,(map_ne_zero_iff _ (hopf K R P).symm.injective).mpr n,
    t.image (hopf K R P).symm.toLinearMap (fun j => hopf_symm_action K R P (K.in_alg j))⟩

theorem noHigher_iff (p : PolarGroup (fullGroup H.horizontal)) :
    NoHigher K μ q δ ↔ K.NoHigher μ 1 q δ := by
  constructor
  · intro t j v κ m a
    exact t v (σ := label j μ κ) (by rwa [label,sub_sub_cancel]) ((weight_iff_class p).mpr a)
  intro t j v σ m a
  apply t v m
  rw [← weight_iff_class p,label,sub_sub_cancel]
  exact a

theorem highest_iff (p : PolarGroup (fullGroup H.horizontal)) :
    Highest K q θ ↔ K.HighWeight q θ := by
  obtain ⟨P⟩ := projection p (kernel_stable H 1)
  constructor
  · rintro ⟨v,x,n,t,b⟩
    obtain ⟨M,ng,ip,fd,⟨R⟩⟩ := cohomology p 1 q
    refine ⟨v,M,ng,ip,fd,R,_,(map_ne_zero_iff _ (hopf K R P).injective).mpr n,
      t.image (hopf K R P).toLinearMap (fun j => hopf_action K R P (K.in_alg j)),?_⟩
    intro γ X a h
    change dm R X (hopf K R P x) = 0
    rw [← hopf_action K R P (mem_algebra (closed_full H) a.1),b _ _ a h]
    exact (hopf K R P).map_zero
  rintro ⟨v,M,ng,ip,fd,R,x,n,t⟩
  refine ⟨v,_,(map_ne_zero_iff _ (hopf K R P).symm.injective).mpr n,
    t.wt.image (hopf K R P).symm.toLinearMap (fun j => hopf_symm_action K R P (K.in_alg j)),?_⟩
  intro γ X a h
  change relAction H q (mem_algebra (closed_full H) a.1) ((hopf K R P).symm x) = 0
  rw [← hopf_symm_action K R P (mem_algebra (closed_full H) a.1),t.top _ _ a h]
  exact (hopf K R P).symm.map_zero

end SymbolComplex.Presentation

end QINilpotent.PaperII
