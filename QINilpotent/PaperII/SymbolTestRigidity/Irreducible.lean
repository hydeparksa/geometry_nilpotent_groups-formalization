module

public import QINilpotent.PaperII.SymbolTestRigidity.Rank
public import QINilpotent.PaperII.Minimal.Example

/-! A cyclic highest line forces irreducibility of the full group. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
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
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {u' v' : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}

theorem irreducible (g : Generated (fullGroup H.horizontal) Y μ) (d : Line Y μ) :
    Adapted.Irreducible (fullGroup H.horizontal) := by
  intro E t
  have inv {A} (m : A ∈ operators (fullGroup H.horizontal)) (x) (y : x ∈ E) : A x ∈ E := by
    obtain ⟨a,p,rfl⟩ := m
    rw [← t a p]
    exact ⟨x,y,rfl⟩
  by_cases h : d.x ∈ E
  · right
    apply top_unique
    rw [← g.spans]
    refine cyclic_le (fun A p v m => inv (principal_sub _ p) _ ?_)
    rw [← d.scalar m]
    exact E.smul_mem _ h
  left
  have no (x) (m : x ∈ E) : d.α x = 0 := by
    have e : d.α x • d.x ∈ E := E.isClosed_of_finiteDimensional.mem_of_tendsto
      (d.limit g x) (.of_forall fun t => inv (normal_mem g (t • Y)) x m)
    exact of_not_not fun z => h ((E.smul_mem_iff z).mp e)
  have f : Orbit.cyclic (fullGroup H.horizontal) (hSpace T μ) ≤ Eᗮ := by
    refine cyclic_le ?_
    intro A r v m
    apply (Submodule.mem_orthogonal E _).mpr
    intro x e
    have z := no _ (inv (adj_mem g.polar (principal_sub _ r)) _ e)
    have l := d.proj ((A†) x)
    rw [z,zero_smul] at l
    rw [← ContinuousLinearMap.adjoint_inner_left]
    have w := congrArg (fun u => ⟪u,v⟫) l
    rw [inner_zero_left] at w
    have u := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right
      (⟨v,m⟩ : hSpace T μ) ((A†) x)
    exact u.symm.trans w
  rw [g.spans] at f
  apply eq_bot_iff.mpr
  intro v m
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal E v).mp (f Submodule.mem_top) v m)

end SymbolTest

end QINilpotent.PaperII
