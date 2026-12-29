module

public import QINilpotent.PaperI.MovingLift.Symbol

/-! A first-layer identity for a Lie lift determines the whole prescribed graded map by induction down the lower central series. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)


variable {P Q} (Φ : Identification P Q)

attribute [local instance] gradedMetric graded_left

def LiftsModulo : Prop :=
  ∃ B : L ≃ₗ[ℝ] M, (∀ x y, B (e.ad x y) = d.ad (B x) (B y)) ∧
    ∀ x, Q.project 0 (B x) - Φ.block (P.project 0 x) ∈ common Q

def Lifts : Prop :=
  ∃ B : L ≃ₗ[ℝ] M, (∀ x y, B (e.ad x y) = d.ad (B x) (B y)) ∧
    ∀ i, ∀ x ∈ series C i, B x ∈ series D i ∧ Q.pr i (B x) = Φ.map (P.pr i x)

theorem lift_symbols (B : L ≃ₗ[ℝ] M) (h : ∀ x y, B (e.ad x y) = d.ad (B x) (B y))
    (p : ∀ x, Q.pr 0 (B x) = Φ.map (P.pr 0 x)) (i : ℕ) :
    ∀ x ∈ series C i, B x ∈ series D i ∧ Q.pr i (B x) = Φ.map (P.pr i x) := by
  induction i with
  | zero => exact fun x _ => ⟨Submodule.mem_top,p x⟩
  | succ i ih =>
    rw [series_succ C]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨u,v,hv,rfl⟩ := ha
      obtain ⟨hm,he⟩ := ih _ hv
      have hu : u ∈ series C 0 := Submodule.mem_top
      have hb : B u ∈ series D 0 := Submodule.mem_top
      rw [h]
      refine ⟨(intrinsic D).lower _ hm,?_⟩
      rw [← Nat.zero_add i,← P.ad_symbol hu hv,← Q.ad_symbol hb hm,p,he,graded_bracket]
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [map_add,ha.2,hb.2]
      exact ⟨(series D (i+1)).add_mem ha.1 hb.1,trivial⟩
    | smul a b _ hb =>
      simp only [map_smul,hb.2]
      exact ⟨(series D (i+1)).smul_mem _ hb.1,trivial⟩

theorem Liftable.lifts {Φ : Identification P Q} (h : Liftable Φ 1) : Lifts Φ := by
  obtain ⟨B,hB,p⟩ := h
  refine ⟨B,hB,lift_symbols Φ B hB (fun x => ?_)⟩
  rw [← Φ.first]
  exact congrArg (fun v : letters Q => v.val.val) (p x)

theorem LiftsModulo.full {Φ : Identification P Q} (h : LiftsModulo Φ)
    (zero : common P = ⊥) : Lifts Φ := by
  obtain ⟨B,hB,p⟩ := h
  refine ⟨B,hB,lift_symbols Φ B hB (fun x => ?_)⟩
  have eq := (block_common Φ.symm _).mpr (p x)
  rw [zero,Submodule.mem_bot] at eq
  have q := (block_inverse Φ _).symm.trans ((congrArg Φ.block eq).trans (map_zero _))
  exact (congrArg Subtype.val (sub_eq_zero.mp q)).trans (block_value Φ _)

end QINilpotent.PaperI.Moving
