module

public import QINilpotent.PaperII.Decay.Polynomial

/-! The ordinary polynomials of bounded degree form a finite
dimensional real vector space. Use the same inductive presentation
as the distributional finite-type theorem. -/
@[expose] public section
namespace QINilpotent.PaperII.Decay
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Cartan Variation
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {n : ℕ}

def polys (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] (n : ℕ) :
    Submodule ℝ (L → ℂ) where
  carrier := {p | Poly n p}
  zero_mem' := Poly.zero _
  add_mem' hp hq := Poly.add hp hq
  smul_mem' r _ hp := Poly.smul hp r

noncomputable def times (l : Dual ℝ L) : (L → ℂ) →ₗ[ℝ] (L → ℂ) where
  toFun p x := l x • p x
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' r u := funext fun x => smul_comm (l x) r (u x)

noncomputable def constants (L : Type*) : ℂ →ₗ[ℝ] (L → ℂ) :=
  LinearMap.pi fun _ => LinearMap.id

theorem poly_step {ι : Type*} (b : Basis ι ℝ (Dual ℝ L)) (n : ℕ) :
    polys L (n+1) ≤ (constants L).range ⊔ ⨆ j, (polys L n).map (times (b j)) := by
  let S := (constants L).range ⊔ ⨆ j, (polys L n).map (times (b j))
  intro p h
  change Poly (n+1) p at h
  change p ∈ S
  generalize he : n+1 = m at h
  induction h with
  | zero => exact S.zero_mem
  | const _ a => exact (show (constants L).range ≤ S from le_sup_left) ⟨a,rfl⟩
  | add _ _ u v => exact S.add_mem (u he) (v he)
  | @mul m l p hp _ =>
    have : n = m := Nat.succ.inj he
    subst m
    induction l using FiniteType.Frame.extend_basis b with
    | zero => simpa only [LinearMap.zero_apply,zero_smul] using! S.zero_mem
    | add f g hf hg =>
      simp only [LinearMap.add_apply,add_smul]
      exact S.add_mem hf hg
    | smul a f hf =>
      simp only [LinearMap.smul_apply,smul_assoc]
      exact S.smul_mem a hf
    | base j =>
      have le : (polys L n).map (times (b j)) ≤ S :=
        (le_iSup (fun s => (polys L n).map (times (b s))) j).trans le_sup_right
      exact le (Submodule.mem_map.mpr ⟨p,hp,rfl⟩)

instance finitePolys (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] (n : ℕ) : FiniteDimensional ℝ (polys L n) := by
  apply Module.Finite.iff_fg.mpr
  induction n with
  | zero =>
    apply Submodule.fg_bot.of_le
    intro p hp
    rw [Submodule.mem_bot]
    exact Poly.at_zero hp
  | succ n ih =>
    let b := Module.finBasis ℝ (Dual ℝ L)
    have h := Submodule.fg_iSup (fun j => (polys L n).map (times (b j))) (fun _ => ih.map _)
    exact ((Submodule.fg_range (constants L)).sup h).of_le (poly_step b n)

end QINilpotent.PaperII.Decay
