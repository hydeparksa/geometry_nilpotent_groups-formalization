module

public import QINilpotent.PaperI.LiftMain.Cycle

/-! One central correction sequence, valid on all pairs and invisible to the ordinary second marking. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {G L H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
variable (A : L →ₗ[ℝ] H) (K : ℕ → L →ₗ[ℝ] H) {ω : ℕ → L → L → H}
    (hc : Central N) (hz : ∀ j a b, ω j a b ∈ third N) (hv : Vanishes e ω)

include hz in
theorem Vanishes.adjust (hv : Vanishes e ω) :
    ∃ B : ℕ → L →ₗ[ℝ] H, (∀ j a, B j a ∈ third N) ∧
      ∀ a b (f : H →ₗ[ℝ] ℝ), Tendsto (fun j => f (ω j a b + B j (e.ad a b))) atTop (𝓝 0) := by
  let Z := (third N).toSubmodule
  let E (j : ℕ) := (read (ω j)).codRestrict Z (read_mem (hz j))
  obtain ⟨B,p,hp,-,he⟩ := central_correction (boundary e) E
  refine ⟨fun j => Z.subtype.comp (B j),fun j a => (B j a).property,fun a b f => ?_⟩
  let z : Chains L := Finsupp.single (a,b) 1
  refine (hv _ (hp z) f).congr' (Eventually.of_forall fun j => ?_)
  apply congrArg f
  change Z.subtype (E j (p z)) = ω j a b + Z.subtype (B j (e.ad a b))
  rw [← he,map_add,show Z.subtype (E j z) = ω j a b from read_one _ a b,boundary_one]

include hc in
theorem der_central (B : L →ₗ[ℝ] H) (hB : ∀ a, B a ∈ third N) (a b : L) :
    der A e a b B = -B (e.ad a b) := by
  rw [der_apply,hc _ _ (hB b),hc _ _ (hB a),sub_zero,zero_sub]

include hc hz hv in
theorem adjust (he : ∀ a b (f : H →ₗ[ℝ] ℝ),
    Tendsto (fun j => f (der A e a b (K j) + ω j a b)) atTop
      (𝓝 (f (A (e.ad a b) - ⁅A a,A b⁆)))) :
    ∃ B : ℕ → L →ₗ[ℝ] H, (∀ j a, B j a ∈ third N) ∧
      ∀ a b (f : H →ₗ[ℝ] ℝ), Tendsto (fun j => f (der A e a b (K j + B j))) atTop
        (𝓝 (f (A (e.ad a b) - ⁅A a,A b⁆))) := by
  obtain ⟨B,hB,hl⟩ := hv.adjust hz
  refine ⟨B,hB,fun a b f => ?_⟩
  have hh := (he a b f).sub (hl a b f)
  rw [sub_zero] at hh
  refine hh.congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [← map_sub,map_add (der _ _ _ _),der_central A hc _ (hB j)]
  congr 1
  abel

end QINilpotent.PaperI.Mark
