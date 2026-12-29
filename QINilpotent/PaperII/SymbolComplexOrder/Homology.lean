module

public import QINilpotent.PaperII.SymbolComplexOrder.Gap
public import QINilpotent.PaperII.SymbolComplexTest.Witness

/-! The cycle description of a weight agrees with the spectra of both homology and cohomology. -/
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
variable {S : Submodule ℂ (M →ₗ[ℝ] ℂ)} {P : Gauge H n} {l : Dual ℂ (Vec M)}

theorem projected_kernel (R : Cohomology H n q M) (P : Gauge H n)
    (b : B' ∈ (cycles e D n q).baseChange ℂ) :
    base (R.project P) B' = 0 ↔ B' ∈ (boundaries H n q).baseChange ℂ := by
  obtain ⟨x,y⟩ := mem_base.mp b
  rw [base_ker,mem_base,R.project_on P x,R.project_on P y,R.kernel,R.kernel]

theorem ChamberC.modl_spectrum (K : ChamberC H ι) (R : Cohomology H n q M) (P : Gauge H n) :
    Nonempty (Spectrum (K.modl R)) := by
  obtain ⟨f⟩ := K.ch_spectrum (n+1)
  apply Diagonal.frame
  let S := Submodule.span ℂ {x | ∃ ν, Eig (K.modl R) ν x}
  have e : (⊤ : Submodule ℂ (Vec (Chain L (n+1)))) ≤ S.comap (base (R.project P)) := by
    rw [← f.basis.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨_,(f.eig j).image (base (R.project P))
      (fun t => action_project H (K.in_alg t) R P)⟩
  apply top_unique
  intro z _
  obtain ⟨u,rfl⟩ := base_onto (R.project_onto P) z
  exact e Submodule.mem_top

theorem weight_iff (R : Cohomology H n q M) (P : Gauge H n) :
    K.Occurs μ n q δ ↔ ∃ z ≠ 0, Eig (K.modl R) (label q μ δ) z := by
  constructor
  · rintro ⟨B,h,b,d⟩
    have e := (cycle_iffC H).mpr ⟨b,h.deg⟩
    exact ⟨_,mt (projected_kernel R P e).mp d,h.wt.image (base (R.project P))
      (fun t => action_project H (K.in_alg t) R P)⟩
  rintro ⟨z,t,a⟩
  obtain ⟨f⟩ := K.ch_spectrum (n+1)
  obtain ⟨C,c⟩ := base_onto R.onto z
  obtain ⟨B,b,r,k⟩ := f.lift (base (R.project P))
    (fun t => action_project H (K.in_alg t) R P) _ (fun t _ => dc_cycle H (K.in_alg t))
    a (sub_cycle C) ((sub_project R P C).trans c)
  obtain ⟨u,v⟩ := (cycle_iffC H).mp b
  exact ⟨_,⟨v,r⟩,u,fun w => t (k.symm.trans ((projected_kernel R P b).mpr w))⟩

theorem cohom_weight_iff (R : Cohomology H n q M) (P : Gauge H n) :
    K.Occurs μ n q δ ↔ ∃ l ≠ 0, RowEig (K.modl R) (label q μ δ) l := by
  rw [weight_iff R P]
  obtain ⟨g⟩ := K.modl_spectrum R P
  constructor
  · rintro ⟨z,n,t⟩
    obtain ⟨j,s⟩ : ∃ j, g.basis.coord j z ≠ 0 := by
      by_contra! h
      exact n (g.coord_ext (fun j => by rw [h,map_zero]))
    rw [t.pair (g.coord j) s]
    exact ⟨_,fun u => s (by rw [u]; rfl),g.coord j⟩
  rintro ⟨l,n,t⟩
  obtain ⟨j,s⟩ : ∃ j, l (g.basis j) ≠ 0 := by
    by_contra! h
    exact n (g.test _ h)
  rw [← (g.eig j).pair t s]
  exact ⟨_,g.basis.ne_zero _,g.eig j⟩

end SymbolComplex

end QINilpotent.PaperII
