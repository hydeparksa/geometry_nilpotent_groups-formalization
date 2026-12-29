module

public import QINilpotent.PaperII.SymbolCohomologyAction.Cup

/-! Pullback by the full graded group on the cohomology quotient. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Cohom
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k q : ℕ}
    {α : Dual ℂ (Vec L)} {ρ : Dual ℂ (Vec V)} {x y : Vec L} {u : Vec V}
    {B : Vec (Chain L (n+1))} {C : Vec (Chain L (n+2))} {Z : Vec (Chain L n)}
variable {X Y : Vec (V →L[ℝ] V)} {r : ℂ}
    {ι : Type*} {K : ChamberC H ι} {μ θ : ι → ℝ}
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {R : Cohomology H n q M} {P : Gauge H n}
variable {S : Submodule ℂ (Classes H 0 n q)} {A : V →L[ℝ] V} {l : Dual ℂ (Vec M)}


noncomputable def groupMap (m : A ∈ operators (fullGroup H.horizontal)) (n q : ℕ) :
    Pull H 0 n q 0 n q where
  map := base (actC H (n+1) A)
  cycles := by
    intro B h
    rw [full_cycles] at h ⊢
    obtain ⟨a,t,rfl⟩ := m
    exact mem_map (fun _ z => push_cycle (extend_realises H t) z) h
  boundaries := by
    intro B h
    rw [full_boundaries] at h ⊢
    obtain ⟨a,t,rfl⟩ := m
    exact mem_map (fun _ z => push_boundary (extend_realises H t) z) h

noncomputable abbrev pullback (m : A ∈ operators (fullGroup H.horizontal)) (n q : ℕ) :=
  (groupMap m n q).cohom

theorem pullback_realise (R : Cohomology H n q M) (P : Gauge H n)
    (m : A ∈ operators (fullGroup H.horizontal)) (l : Dual ℂ (Vec M)) :
    pullback m n q (realise R P l) = realise R P (l.comp (base (actM R.ρ A))) := by
  have t : (R.project P).comp (actC H (n+1) A) = (actM R.ρ A).comp (R.project P) :=
    LinearMap.ext (R.project_op P m)
  rw [realise_apply,pullback,Pull.on_class,realise_apply,equal_iff]
  intro B _
  change l (base (R.project P) (base (actC H _ A) B)) = l (base (actM R.ρ A) (base (R.project P) B))
  apply congrArg l
  rw [← LinearMap.comp_apply,← base_comp,t,base_comp,LinearMap.comp_apply]

def Stable (S : Submodule ℂ (Classes H 0 n q)) :=
  ∀ ⦃A⦄, ∀ m : A ∈ operators (fullGroup H.horizontal), ∀ z ∈ S, pullback m n q z ∈ S

def Moves (S : Submodule ℂ (Classes H 0 n q)) :=
  ∃ X, ∃ t : X ∈ semisimpleC (fullGroup H.horizontal), ∃ z ∈ S, act (mem_algebra (closed_full H) t) n q z ≠ 0

noncomputable def rows (R : Cohomology H n q M) (P : Gauge H n)
    (S : Submodule ℂ (Classes H 0 n q)) : Submodule ℂ (M →ₗ[ℝ] ℂ) :=
  S.comap ((realise R P).toLinearMap.comp (LinearMap.liftBaseChangeEquiv ℂ).toLinearMap)

theorem mem_rows : row l ∈ rows R P S ↔ realise R P l ∈ S := by
  change realise R P (extC (row l)) ∈ S ↔ _
  rw [extC_row]

theorem Stable.rows_stable (h : Stable S) (R : Cohomology H n q M) (P : Gauge H n) :
    R.Stable (rows R P S) := by
  intro A m w t
  change realise R P (extC (w.comp (R.ρ.act A).toLinearMap)) ∈ S
  rw [extC_comp]
  exact pullback_realise R P m (extC w) ▸ h m _ t

theorem Moves.moves_rows (h : Moves S) (R : Cohomology H n q M) (P : Gauge H n) :
    MovesC R (rows R P S) := by
  obtain ⟨X,m,z,d,t⟩ := h
  obtain ⟨l,rfl⟩ := (realise R P).surjective z
  refine ⟨X,m,l,mem_rows.mpr d,?_⟩
  by_contra! e
  apply t
  rw [act_realise,show l.comp (dm R X) = 0 from LinearMap.ext e]
  exact (realise R P).map_zero

end SymbolComplex.Cohom

end QINilpotent.PaperII
