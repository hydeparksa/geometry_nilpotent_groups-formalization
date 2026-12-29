module

public import QINilpotent.PaperII.SymbolCohomologyQuotient.Ambient

/-! Cohomological restriction and cup product agree with the cycle tests of §20. -/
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


theorem restriction_iff (ρ : Dual ℂ (Vec V)) (l : Dual ℂ (Vec M)) :
    restriction H ρ n q (realise R P l) ≠ 0 ↔ Restricted R ρ l := by
  rw [realise_apply,restriction,Pull.on_nonzero]
  constructor
  · rintro ⟨B,d,t⟩
    obtain ⟨v,u⟩ := ideal_cycles.mp d
    obtain ⟨C,rfl⟩ := sub_onto v
    exact ⟨C,u,fun h => t ((cochain_on R P l C).trans h)⟩
  rintro ⟨C,d,t⟩
  exact ⟨_,ideal_cycles.mpr ⟨sub_cycle C,d⟩,fun h => t ((cochain_on R P l C).symm.trans h)⟩

theorem product_iff (ρ : Dual ℂ (Vec V)) (l : Dual ℂ (Vec M)) :
    product H ρ n q (realise R P l) ≠ 0 ↔ Multiplied R ρ l := by
  rw [realise_apply,product,LinearMap.comp_apply,restriction,Pull.on_class,wedgeBy,Pull.on_nonzero]
  constructor
  · rintro ⟨C,d,t⟩
    have r := (ideal_cycles.mp (cap_cycles ρ d)).1
    rw [full_cycles] at d
    obtain ⟨B,u⟩ := sub_onto r
    obtain ⟨A,rfl⟩ := sub_onto d
    refine ⟨A,B,u.symm,fun h => t ?_⟩
    change (cochainMap R P l).val (capMap H ρ _ (sub e D _ _ A)) = 0
    rw [← u,cochain_on,h]
  rintro ⟨A,B,d,t⟩
  refine ⟨_,sub_cycles H A,?_⟩
  change (cochainMap R P l).val (con _ (cov H ρ) (sub e D _ _ A)) ≠ 0
  rw [d,cochain_on]
  exact t

include P in
theorem product_restricted (ρ : Dual ℂ (Vec V)) (l : Dual ℂ (Vec M))
    (t : Multiplied R ρ l) : Restricted R ρ l := by
  rw [← restriction_iff R P]
  intro s
  exact ((product_iff R P ρ l).mpr t) (by rw [product,LinearMap.comp_apply,s,map_zero])

end SymbolComplex.Cohom

end QINilpotent.PaperII
