module

public import QINilpotent.PaperII.SymbolLossIdeal.Restriction

/-! Dividing the class by the highest covector on cycles gives a covector on the ideal. Its value on any boundary in that ideal is zero. -/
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

def Divides (R : Cohomology H 1 q M) (P : Gauge H 1) (d : Line Y μ)
    (w : M →ₗ[ℝ] ℂ) (ℓ : Chain L 1 →ₗ[ℝ] ℂ) :=
  ∀ C, Cycle e C → ℓ (cap (axis H d.α) 1 C) = w (R.project P C)

def IdealClosed (H : Stratified e D i c) (d : Line Y μ) (ℓ : Chain L 1 →ₗ[ℝ] ℂ) :=
  ∀ C, cap (axis H d.α) 1 C = 0 → ℓ (boundaryMap H 1 C) = 0

include g

theorem divides (P : Gauge H 1) (k : R.Highest Y μ δ w) (z : ¬ R.Restricted d δ w) :
    ∃ ℓ, Divides R P d w ℓ := by
  let S := (boundaryMap H 1).ker
  have t : ((cap (axis H d.α) 1).comp S.subtype).ker ≤
      ((w.comp (R.project P)).comp S.subtype).ker :=
    fun B m => restriction g k z ((cycle_iff H).mpr B.property) m
  obtain ⟨l,h⟩ := factor_add t
  exact ⟨l,fun C a => h ⟨C,(cycle_iff H).mp a⟩⟩

theorem Divides.closed (h : Divides R P d w ℓ) : IdealClosed H d ℓ := by
  intro C t
  have m := h _ (boundary_cycle H (insertAt 2 (i d.x) C))
  rw [projected_boundary g,map_zero,boundary_cap,cap_insert_id (top_axis H d) t,
    negative,map_smul] at m
  exact (smul_eq_zero.mp m).resolve_left (by norm_num)

theorem Divides.witness (h : Divides R P d w ℓ) (k : R.Highest Y μ δ w) :
    ∃ B : Chain L 2, Pure H μ q δ B ∧ Cycle e B ∧ ℓ (cap (axis H d.α) 1 B) ≠ 0 := by
  obtain ⟨p⟩ := select H μ 2 q δ
  obtain ⟨f⟩ := frame g
  obtain ⟨x,b⟩ := DFunLike.ne_iff.mp k.ne
  obtain ⟨C,t⟩ := R.project_onto P x
  have z : w (R.project P (p.J C)) ≠ 0 := by
    rw [row_selection g k p,t]
    exact b
  have a := p.pure f C
  have u := Gauge.cycle P (p.J C)
  refine ⟨_,P.pure g a,u,?_⟩
  rw [h _ u,R.project_on P (show P.P _ ∈ cycles e D 1 q from ⟨u,(P.pure g a).1⟩)]
  have l : R.project P (p.J C) = R.cls ⟨_,u,(P.pure g a).1⟩ := by
    apply congrArg R.cls
    apply Subtype.ext
    exact congrArg P.P (cut_on H a.1)
  rwa [← l]

theorem Divides.lower (h : Divides R P d w ℓ) (k : R.Highest Y μ δ w)
    (m : X ∈ lowering (fullGroup H.horizontal) Y) (b : Cycle e B₂) :
    ℓ (pushChain (extend H (NormedSpace.exp X)) 1 (cap (axis H d.α) 1 B₂)) =
      ℓ (cap (axis H d.α) 1 B₂) := by
  have t := g.closed.exp_mem (raising_le _ _ m)
  have n : Cycle e (pushChain (extend H (NormedSpace.exp X)) 2 B₂) := by
    obtain ⟨a,u,r⟩ := t
    rw [← r]
    apply (cycle_iff H).mpr
    rw [boundary_natural (extend_realises H u),(cycle_iff H).mp b,map_zero]
  have e := h _ n
  rw [cap_natural,axis_fixed g d m,R.project_op P t,k.fixed _ m,← h _ b] at e
  exact e

end SymbolLoss

end QINilpotent.PaperII
