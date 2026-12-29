module

public import QINilpotent.PaperI.FibreDegree.Factor

/-! Only the cubic relations have to be tested to descend the lift. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N] [IsIsometricSMul N N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {m : ℕ}
    (T : Stratified d D' j m)
variable {π : G →* N} (h : Flow.Graded d j e i π LinearMap.id)
variable {Y R : Type*} [Group Y] [MetricSpace Y] [IsTopologicalGroup Y] [IsIsometricSMul Y Y]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    {a : ExpChart Y R} {b : V →ₗ[ℝ] R} {D'' : Dilations Y} {n : ℕ}
    (S : Stratified a D'' b n)
    {ρ : N →* Y} (p : Flow.Graded a b d j ρ LinearMap.id)
    (sep : ∀ x, ρ x = 1 → T.truncation.w x = 0 → T.truncation.z x = 0 → x = 1)

include H T h S p sep

omit [IsIsometricSMul Y Y] in
theorem descend {F : G → N} {φ : Y ≃ Y} (hf : LipschitzWith K F)
    (one : F 1 = 1) (comm : ∀ x, ρ (F x) = φ (ρ (π x)))
    (cubic : ∀ y ∈ stratum e i 2, π (e.exp y) = 1 → T.truncation.z (F (e.exp y)) = 0) :
    ∃ U : N → N, (∀ x, U (π x) = F x) ∧ Along T.horizontal U ∧ U 1 = 1 ∧
      ∀ x, ρ (U x) = φ (ρ x) := by
  have base : φ 1 = 1 := by simpa [one] using (comm 1).symm
  have kernel (x : G) (hx : π x = 1) : ρ (F x) = 1 := by rw [comm,hx,map_one,base]
  have first (x : G) : T.horizontal.p (F x) = S.horizontal.p (φ (ρ (π x))) := by
    rw [← comm,p.horizontal S T,LinearMap.id_apply]
  have hp (x : G) (hx : π x = 1) : T.horizontal.p (F x) = 0 := by
    rw [first,hx,map_one,base,S.horizontal.one]
  have hπ := graded_onto T h Function.surjective_id
  have hρ := graded_onto S p Function.surjective_id
  have onto : Function.Surjective (T.horizontal.p ∘ F) := by
    intro v
    obtain ⟨x,hx⟩ := (φ.surjective.comp (hρ.comp hπ)) (S.horizontal.lift v)
    exact ⟨x,(first x).trans ((congrArg S.horizontal.p hx).trans (S.horizontal.proj v))⟩
  have left (x : G) (hx : π x = 1) (y : G) : F (x*y) = F x * F y := by
    refine fibre H T hf one x (fun z => ?_) y
    rw [first,first,map_mul π,hx,one_mul]
  have kill (x : G) (hx : π x = 1) : F x = 1 :=
    sep _ (kernel x hx) (second_vanish H T h hf one left hp onto cubic hx)
      (cubic_vanish H T h hf one left cubic hx)
  obtain ⟨U,eq,hl⟩ := factor H T h hf left kill
  refine ⟨U,eq,hl,by simpa [one] using eq 1,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := hπ x
  rw [eq,comm]

end QINilpotent.PaperI.Geometry
