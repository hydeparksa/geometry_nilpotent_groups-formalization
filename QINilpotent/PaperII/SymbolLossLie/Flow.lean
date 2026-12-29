module

public import QINilpotent.PaperII.SymbolLossLie.Differentiation

/-! An approximate bracket map intertwines infinitesimal flows in the degrees where it is already defined. -/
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
variable {M : Type uv} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}
    {C₁ : Chain L 1} {C₃ : Chain L 3}
    {ξ : L →L[ℝ] ℝ}
variable {W : Type*} [LieRing W] [LieAlgebra ℝ W] [FiniteDimensional ℝ W]
    {f : V →ₗ[ℝ] W} {F : L →ₗ[ℝ] W} {A : End ℝ W}
variable (g : Generated (fullGroup H.horizontal) Y μ)

variable (p : Approx H f q F) (m : X ∈ alg (fullGroup H.horizontal)) (dA : Acts f X A)
include p m dA

omit [FiniteDimensional ℝ W] in
theorem Approx.jet_first (v : V) :
    Jet A (fun t => F (extend H (flow X t) (i v))) := by
  have eq (t : ℝ) : extend H (flow X t) (i v) = i (flow X t v) := (extend_flow H m t).first _
  intro l
  simp only [eq,p.first]
  rw [flow_unit,one_apply_eq_self,dA.2]
  have z : HasDerivAt (fun t => flow X t v) (X v) 0 :=
    (ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp_hasDerivAt _ (flow_deriv_zero X)
  exact (l.comp f).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ z

theorem Approx.jet (h : x ∈ stratum e i j) (b : j+1 < q) :
    Jet A (fun t => F (extend H (flow X t) x)) := by
  induction j generalizing x with
  | zero =>
    rw [stratum] at h
    obtain ⟨v,rfl⟩ := h
    exact p.jet_first m dA v
  | succ j ih =>
    let E := jets A (fun t => F.comp (extend H (flow X t)).toLinearMap)
    suffices stratum e i (j+1) ≤ E from this h
    rw [stratum]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,y,hy,rfl⟩
    change Jet A (fun t => F (extend H (flow X t) (e.ad (i v) y)))
    have eq (t : ℝ) : F (extend H (flow X t) (e.ad (i v) y)) =
        ⁅F (extend H (flow X t) (i v)), F (extend H (flow X t) y)⁆ := by
      have z := extend_flow H m t
      exact (congrArg F (z.bracket H _ _)).trans (p.bracket
        (z.graded 0 _ (mem_first_stratum e i v)) (z.graded j _ hy) (by omega))
    simp_rw [eq]
    exact (p.jet_first m dA v).bracket (ih hy (by omega)) dA

include g in
theorem Approx.jet_read (b : chainWeight e D q B₂) :
    Jet A (fun t => read F (pushChain (extend H (flow X t)) 2 B₂)) := by
  let E := jets A (fun t => (read F).comp (pushChain (extend H (flow X t)) 2))
  change B₂ ∈ E
  refine weighted g b E ?_
  intro δ B h
  refine atom_two g h E ?_
  intro j κ x k ν y u v s _
  change Jet A (fun t => read F (pushChain (extend H (flow X t)) 2 (pair x y)))
  simp_rw [pair_push,read_pair]
  exact (p.jet m dA (u.letter g).1 (by omega)).bracket
    (p.jet m dA (v.letter g).1 (by omega)) dA

include g in
theorem Factors.equivariance {P : M →ₗ[ℝ] W} (h : Factors R F P) (r : M) :
    P (R.ρ.d X r) = A (P r) := by
  obtain ⟨C,rfl⟩ := R.onto r
  have t := p.jet_read g m dA C.property.2
  have eq (s : ℝ) : read F (pushChain (extend H (flow X s)) 2 C.val) =
      P (R.ρ.act (flow X s) (R.cls C)) := by
    obtain ⟨a,ma,v⟩ := g.closed.line m s
    rw [← v,← R.transform (extend_realises H ma),h]
  simp_rw [eq] at t
  apply (Module.evalEquiv ℝ W).injective
  apply LinearMap.ext
  intro l
  have y := t l
  dsimp only at y
  rw [flow_unit,R.ρ.one,one_apply_eq_self] at y
  exact ((l.comp P).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
    (Detection.vector_deriv R.ρ X (R.cls C))).unique y

end SymbolLoss

end QINilpotent.PaperII
