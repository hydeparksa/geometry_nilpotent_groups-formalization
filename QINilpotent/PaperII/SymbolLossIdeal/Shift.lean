module

public import QINilpotent.PaperII.SymbolLossIdeal.Point

/-! Iteration of the adjoint of the top generator preserves the derived ideal. On its abelianisation this adjoint commutes with every lowering. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolLoss
open SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {b₁ : V ≃ₗ[ℝ] V} {A₁ : L →L[ℝ] L}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}
    {C₁ : Chain L 1} {C₃ : Chain L 3}
    {ξ : L →L[ℝ] ℝ}
variable {P : Gauge H 1} {ℓ : Chain L 1 →ₗ[ℝ] ℂ}
  (g : Generated (fullGroup H.horizontal) Y μ)
variable {φ : L →ₗ[ℝ] ℂ}

noncomputable def shift (_H : Stratified e D i c) (d : Line Y μ) (k : ℕ) : End ℝ L :=
  ((e.ad (i d.x)).toLinearMap)^k

omit [FiniteDimensional ℝ L] in
theorem shift_zero (H : Stratified e D i c) (d : Line Y μ) (x : L) : shift H d 0 x = x := rfl

omit [FiniteDimensional ℝ L] in
theorem shift_succ (H : Stratified e D i c) (d : Line Y μ) (k : ℕ) (x : L) :
    shift H d (k+1) x = e.ad (i d.x) (shift H d k x) := by
  rw [shift,pow_succ']
  rfl

omit [FiniteDimensional ℝ L] in
theorem shift_right (H : Stratified e D i c) (d : Line Y μ) (k : ℕ) (x : L) :
    shift H d (k+1) x = shift H d k (e.ad (i d.x) x) := by
  rw [shift,pow_succ]
  rfl

theorem axis_ad (H : Stratified e D i c) (d : Line Y μ) (x y : L) :
    axis H d.α (e.ad x y) = 0 := by
  change d.α (H.first _) = 0
  rw [H.first_ad,map_zero]

theorem axis_first (H : Stratified e D i c) (d : Line Y μ) (v : V) :
    axis H d.α (i v) = d.α v := by
  change d.α (H.first _) = _
  rw [H.first_incl]

theorem shift_axis (h : axis H d.α x = 0) (k : ℕ) :
    axis H d.α (shift H d k x) = 0 := by
  cases k with
  | zero => exact h
  | succ k => rw [shift_succ,axis_ad]

def Abelian (H : Stratified e D i c) (d : Line Y μ) (φ : L →ₗ[ℝ] ℂ) :=
  ∀ x y, axis H d.α x = 0 → axis H d.α y = 0 → φ (e.ad x y) = 0

theorem IdealClosed.abelian (m : IdealClosed H d ℓ) : Abelian H d (ℓ.comp point) := by
  intro x y h k
  have t := m (pair x y) (by rw [pair_cap,h,k,zero_smul,zero_smul,smul_zero,add_zero])
  rw [pair_boundary,map_smul] at t
  exact (smul_eq_zero.mp t).resolve_left (by norm_num)

theorem Abelian.ad (h : Abelian H d φ) :
    Abelian H d (φ.comp (e.ad (i d.x)).toLinearMap) := by
  intro x y b c
  change φ (e.ad (i d.x) (e.ad x y)) = 0
  rw [ExpChart.ad_leibniz H.smooth,map_add,h _ _ (axis_ad H d _ _) c,
    h _ _ b (axis_ad H d _ _),zero_add]

theorem Abelian.shifted (h : Abelian H d φ) (k : ℕ) :
    Abelian H d (φ.comp (shift H d k)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [shift,pow_succ]
    exact ih.ad

theorem Abelian.transport (h : Abelian H d φ) (m : Realises H b₁ A₁)
    (s : (axis H d.α).comp A₁ = axis H d.α) (z : axis H d.α x = 0) (k : ℕ) :
    φ (A₁ (shift H d k x)) = φ (shift H d k (A₁ x)) := by
  induction k generalizing φ with
  | zero => rfl
  | succ k ih =>
    have u (v) : axis H d.α (A₁ v) = axis H d.α v := DFunLike.congr_fun s v
    have t := h (A₁ (i d.x) - i d.x) (A₁ (shift H d k x)) (by rw [map_sub,u,sub_self])
      (by rw [u,shift_axis z])
    rw [map_sub,sub_apply,map_sub,sub_eq_zero] at t
    rw [shift_succ,shift_succ,Homology.bracket m,t]
    exact ih h.ad

include g in
theorem shift_letter (d : Line Y μ) (a : Letter H μ 0 δ x) (k : ℕ) :
    Letter H μ k δ (shift H d k x) := by
  induction k with
  | zero => exact a
  | succ k ih =>
    rw [shift_succ]
    simpa only [zero_add] using (top_letter g d).ad g ih

end SymbolLoss

end QINilpotent.PaperII
