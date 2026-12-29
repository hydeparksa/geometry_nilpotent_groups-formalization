module

public import QINilpotent.PaperI.LiftGraph.Support

/-! Contracting fields constrained to ideals, including products that are only integrable. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {N J : LieIdeal ℝ H} {p q : Values H (Hilbert μ)}
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

theorem Within.induction (hp : Within N p) {P : Values H (Hilbert μ) → Prop}
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (pure : ∀ x ∈ N, ∀ z, P (simple x z)) : P p := by
  obtain ⟨k,hk⟩ := (LinearMap.id (M := N.toSubmodule) (R := ℝ)).exists_extend
  have he : push (N.toSubmodule.subtype.comp k) p = p :=
    hp.push_eq (g := LinearMap.id) (fun x hx =>
      congrArg Subtype.val (LinearMap.congr_fun hk ⟨x,hx⟩))
  rw [← he]
  generalize p = u
  induction u using Mark.induction with
  | zero => rw [map_zero]; exact zero
  | add v w hv hw => rw [map_add]; exact add _ _ hv hw
  | pure v z => rw [push_simple]; exact pure _ (k v).property z

theorem Within.pair_mem (hp : Within N p) (hq : Within J q) :
    pair (bracket H) p q ∈ ⁅N,J⁆ := by
  apply hp.induction
  · simp
  · intro a b ha hb
    rw [map_add,LinearMap.add_apply]
    exact (⁅N,J⁆ : LieIdeal ℝ H).add_mem ha hb
  intro x hx z
  apply hq.induction
  · simp
  · intro a b ha hb
    rw [map_add]
    exact (⁅N,J⁆ : LieIdeal ℝ H).add_mem ha hb
  intro y hy w
  rw [on_simple]
  exact (⁅N,J⁆ : LieIdeal ℝ H).smul_mem _ (LieSubmodule.lie_mem_lie hx hy)

theorem Within.pair_beta {W : Type*} [AddCommGroup W] [Module ℝ W]
    (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
    (hp : Within N p) (hq : Within N q) :
    T.p (pair (bracket H) p q) = pair (beta V T) (push V.p p) (push V.p q) := by
  apply hp.induction
  · simp
  · intro a b ha hb
    simp only [map_add,LinearMap.add_apply,ha,hb]
  intro x hx z
  apply hq.induction
  · simp
  · intro a b ha hb
    simp only [map_add,ha,hb]
  intro y hy w
  rw [on_simple,push_simple,push_simple,on_simple,beta_proj V T hx hy,map_smul,bracket_apply]

end QINilpotent.PaperI.Mark
