module

public import QINilpotent.PaperII.SymbolLossWeight.Basic

/-! A homogeneous cycle representative exists in every loss space, by projecting onto one weight in the quotient. -/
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
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}
    {g : Generated (fullGroup H.horizontal) Y μ}

def chains (H : Stratified e D i c) (μ δ : T →ₗ[ℝ] ℝ) (j n : ℕ) :
    Submodule ℝ (Chain L n) where
  carrier := {C | Pure H μ j δ C}
  zero_mem' := ⟨fun _ _ _ => by simp,fun _ => by rw [map_zero,smul_zero]⟩
  add_mem' {x y} h k := by
    refine ⟨fun r hr b => ?_,fun Z => ?_⟩
    · rw [add_apply,h.1 r hr _,k.1 r hr _,
        add_apply,smul_add]
    · rw [map_add,h.2,k.2,smul_add]
  smul_mem' r x h := by
    refine ⟨fun s hs b => ?_,fun Z => ?_⟩
    · rw [smul_apply,h.1 s hs _,smul_apply,smul_comm]
    · rw [map_smul,h.2,smul_comm]

noncomputable def represented (R : Cohomology H 1 q M) (μ δ : T →ₗ[ℝ] ℝ) : Submodule ℝ M :=
  ((chains H μ δ q 2).comap (cycles e D 1 q).subtype).map R.cls

theorem representative (g : Generated (fullGroup H.horizontal) Y μ)
    (t : r ∈ weight (R.ρ.axis T) (label q μ δ)) :
    ∃ B : cycles e D 1 q, Pure H μ q δ B.val ∧ R.cls B = r := by
  let W := weight (R.ρ.axis T) (label q μ δ)
  let E := represented R μ δ
  obtain ⟨P⟩ := projection g.polar (kernel_stable H 1)
  obtain ⟨f⟩ := frame g
  have b (C : Chain L 2) : W.starProjection (R.project P C) ∈ E := by
    induction C using pure_induction f with
    | zero => rw [map_zero,map_zero]; exact E.zero_mem
    | add A B h k => rw [map_add,map_add]; exact E.add_mem h k
    | mul s B h => rw [map_smul,map_smul]; exact E.smul_mem s h
    | base j κ C b =>
      by_cases z : j = q
      · subst j
        have k := P.pure g b
        let B : cycles e D 1 q := ⟨_,Gauge.cycle P C,k.1⟩
        have u : R.project P C = R.cls B := by
          apply congrArg R.cls
          apply Subtype.ext
          exact congrArg P.P (cut_on H b.1)
        rw [u]
        have m : R.cls B ∈ weight (R.ρ.axis T) (label q μ κ) :=
          class_weight g k (Gauge.cycle P C)
        by_cases e : κ = δ
        · subst κ
          rw [Submodule.starProjection_eq_self_iff.mpr (show R.cls B ∈ W from m)]
          exact ⟨B,k,rfl⟩
        have a : R.cls B ∈ Wᗮ := (Submodule.mem_orthogonal W _).mpr fun _ h =>
          Rep.orthogonal_weights g.torus (fun l => e ((label_inj q μ) l).symm) h m
        rw [(Submodule.starProjection_apply_eq_zero_iff _).mpr a]
        exact E.zero_mem
      have m : R.project P C = 0 := by
        suffices R.project P C = R.cls 0 by rw [this,map_zero]
        apply congrArg R.cls
        apply Subtype.ext
        change P.P (cut H _ q C) = 0
        rw [cut_off H b.1 z,map_zero]
      rw [m,map_zero]
      exact E.zero_mem
  obtain ⟨C,h⟩ := R.project_onto P r
  have a := b C
  rw [h,Submodule.starProjection_eq_self_iff.mpr t] at a
  exact a

theorem occurrence (g : Generated (fullGroup H.horizontal) Y μ)
    (t : r ∈ weight (R.ρ.axis T) (label q μ δ)) (z : r ≠ 0) :
    ∃ B : Chain L 2, Pure H μ q δ B ∧ Cycle e B ∧ B ∉ boundaries H 1 q := by
  obtain ⟨B,b,e⟩ := representative g t
  exact ⟨B.val,b,B.property.1,fun v => z (e.symm.trans ((R.kernel B).mpr v))⟩

end SymbolLoss

end QINilpotent.PaperII
