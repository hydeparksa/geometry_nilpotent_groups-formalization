module

public import QINilpotent.PaperII.SymbolCohomologyLong.Wedge

/-! The kernel of restriction is the image of wedging with the horizontal class. -/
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
variable {η : Dual ℂ (Vec V)} {m r : ℕ}

variable (s : ρ u = 1)


theorem restrict_wedge (v : Classes H ρ n q) :
    restriction H ρ (n+1) (q+1) (wedgeBy H ρ n q v) = 0 := by
  obtain ⟨l,rfl⟩ := (coboundaries H ρ n q).mkQ_surjective v
  rw [wedgeBy,Pull.on_class,restriction,Pull.on_zero]
  intro C t
  change l.val (capMap H ρ (n+1) C) = 0
  rw [(in_domain.mp t.1).2,map_zero]

include s

theorem of_restricted_zero (l : cocycles H 0 (n+1) (q+1))
    (v : restriction H ρ (n+1) (q+1) (cls H 0 (n+1) (q+1) l) = 0) :
    cls H 0 (n+1) (q+1) l ∈ (wedgeBy H ρ n q).range := by
  let j := (cyclesC H 0 (n+1) (q+1)).subtype
  have t : ((capMap H ρ (n+1)).comp j).ker ≤ (l.val.comp j).ker := by
    intro w k
    exact ((restrictMap H ρ (n+1) (q+1)).on_zero l).mp v w.val
      (ideal_cycles.mpr ⟨(ideal_cycles.mp w.property).1,k⟩)
  obtain ⟨f,w⟩ := SymbolTest.factor t
  have r (C : Vec (Chain L (n+2))) (d : C ∈ cyclesC H 0 (n+1) (q+1)) :
      f (capMap H ρ _ C) = l.val C := w ⟨C,d⟩
  have h : f ∈ cocycles H ρ n q := by
    refine closed_iff.mpr (fun C d => ?_)
    have e := con_bd H ρ (ins (n+2) (base i u) C)
    rw [show con _ _ _ = C from cap_insert s d] at e
    have z := (r _ (bd_cycle (insert_domain u d))).trans
      (closed_iff.mp l.property _ (insert_domain u d))
    change f (con _ _ _) = 0 at z
    rwa [eq_neg_of_add_eq_zero_left e,map_neg,neg_eq_zero] at z
  exact ⟨cls H ρ n q ⟨_,h⟩,(equal_iff _ _).mpr r⟩

theorem range_wedge (H : Stratified e D i c) (n q : ℕ) :
    (wedgeBy H ρ n q).range = (restriction H ρ (n+1) (q+1)).ker := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact restrict_wedge v
  intro z t
  obtain ⟨l,rfl⟩ := (coboundaries H 0 (n+1) (q+1)).mkQ_surjective z
  exact of_restricted_zero s l t

end SymbolComplex.Cohom

end QINilpotent.PaperII
