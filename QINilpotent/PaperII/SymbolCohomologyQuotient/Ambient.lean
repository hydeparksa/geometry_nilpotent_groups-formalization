module

public import QINilpotent.PaperII.SymbolCohomologyQuotient.Pull

/-! An ambient homology model identifies its full complex dual with Chevalley–Eilenberg cohomology. -/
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
variable {η : Dual ℂ (Vec V)} {m r : ℕ} {l s : Cochain L (n+1)}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    (R : Cohomology H n q M) (P : Gauge H n)


noncomputable def cochainMap : Dual ℂ (Vec M) →ₗ[ℂ] cocycles H 0 n q :=
  (base (R.project P)).dualMap.codRestrict _ (fun l => by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro B t
    have d := square_zero H 0 n q t
    rw [full_cycles] at d
    rw [full_boundaries] at t
    change l (base (R.project P) B) = 0
    rw [(projected_kernel R P d).mpr t,map_zero])

theorem cochain_on (l : Dual ℂ (Vec M)) (C : Vec (cycles e D n q)) :
    (cochainMap R P l).val (sub e D n q C) = l (base R.cls C) :=
  congrArg l (sub_project R P C)

omit [FiniteDimensional ℝ V] in
theorem sub_cycles (H : Stratified e D i c) (C : Vec (cycles e D n q)) :
    sub e D n q C ∈ cyclesC H 0 n q := by
  rw [full_cycles]
  exact sub_cycle _

theorem realised_bijective : Function.Bijective ((cls H 0 n q).comp (cochainMap R P)) := by
  constructor
  · intro l k a
    apply LinearMap.ext
    intro z
    obtain ⟨C,rfl⟩ := base_onto R.onto z
    exact (cochain_on R P l C).symm.trans
      (((equal_iff _ _).mp a _ (sub_cycles H C)).trans (cochain_on R P k C))
  intro z
  obtain ⟨l,rfl⟩ := (coboundaries H 0 n q).mkQ_surjective z
  have d : (base R.cls).ker ≤ (l.val.comp (sub e D n q)).ker := by
    intro C t
    have b : sub e D n q C ∈ boundariesC H 0 n q := by
      rw [full_boundaries]
      exact (projected_kernel R P (sub_cycle C)).mp
        ((sub_project R P C).trans (LinearMap.mem_ker.mp t))
    exact (Submodule.mem_dualAnnihilator _).mp l.property _ b
  obtain ⟨k,v⟩ := SymbolTest.factor d
  refine ⟨k,(equal_iff _ _).mpr ?_⟩
  intro B t
  rw [full_cycles] at t
  obtain ⟨C,rfl⟩ := sub_onto t
  rw [cochain_on]
  exact v C

noncomputable def realise : Dual ℂ (Vec M) ≃ₗ[ℂ] Classes H 0 n q :=
  LinearEquiv.ofBijective ((cls H 0 n q).comp (cochainMap R P)) (realised_bijective R P)

theorem realise_apply (l : Dual ℂ (Vec M)) :
    realise R P l = cls H 0 n q (cochainMap R P l) := rfl

theorem realise_independent (Q : Gauge H n) : realise R P = realise R Q := by
  apply LinearEquiv.ext
  intro l
  refine (equal_iff _ _).mpr ?_
  intro B t
  rw [full_cycles] at t
  obtain ⟨C,rfl⟩ := sub_onto t
  rw [cochain_on,cochain_on]

end SymbolComplex.Cohom

end QINilpotent.PaperII
