module

public import QINilpotent.PaperII.Weak.Estimates

/-! Paper II §2, red:minimal. A global Lipschitz solution annihilated
by all words of a fixed length has constant horizontal increments.
Mixed words enter when we change the direction of translation. -/
@[expose] public section
namespace QINilpotent.PaperII.FiniteType
open Module

variable {V M : Type*} [AddCommGroup M] [Module ℂ M]
    {X : V → End ℂ M} {F : M} {m : ℕ}

theorem killed.power (h : killed X m F) (v : V) : (X v ^ m) F = 0 := by
  have eq (n : ℕ) : word X (List.replicate n v) = X v ^ n := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [List.replicate_succ,word_cons,ih,pow_succ']
  rw [← eq]
  exact h _ (List.length_replicate ..)

theorem killed.field (h : killed X m F) (v : V) : killed X m (X v F) := by
  intro w len
  have eq := h.longer (w++[v]) (by simp [len])
  rw [word_append,mul_apply_eq_comp] at eq
  exact eq

end QINilpotent.PaperII.FiniteType

namespace QINilpotent.PaperII
open Module MeasureTheory Measure NNReal FiniteType

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}

theorem generates.constant {Y : Type*} (gen : generates P) {f : G → Y}
    (h : ∀ v x, f (x * P.lift v) = f x) (y : G) : f y = f 1 := by
  have inc : (P.lines ⊤).generators ⊆ (periods f : Set G) := by
    intro g hg
    obtain ⟨v,_,rfl⟩ := (P.mem_generators ⊤).mp hg
    exact h v
  have all := (Subgroup.closure_le _).mpr inc
  rw [show Subgroup.closure _ = ⊤ from gen] at all
  have eq : f (1 * y) = f 1 := all (Subgroup.mem_top y) 1
  rwa [one_mul] at eq

namespace Weak
variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ρ : Measure G}
    [IsFiniteMeasureOnCompacts ρ] [IsMulRightInvariant ρ] {law : smoothLaw e}
    {f : C(G, ℝ)} {m : ℕ}

theorem bounded_invariant (bd : ∃ C, ∀ x, ‖f x‖ ≤ C)
    (h : killed (horizontal law Set.univ P.incl) m (regular ρ e Set.univ f)) (v : V) :
    regular ρ e Set.univ (right f (P.lift v)) = regular ρ e Set.univ f := by
  obtain ⟨C,b⟩ := bd
  have move : moves law (P.incl v) (regular ρ e Set.univ f) := moving_test ρ law f _
  apply LinearMap.ext
  intro φ
  have eq := move.constant (regular_bounded ρ law _ b) (m := m) (h.power v) φ 1
  rwa [right_pair,one_smul] at eq

variable [IsIsometricSMul G G] {K : ℝ≥0}

theorem regular_increment (hf : LipschitzWith K f)
    (h : killed (horizontal law Set.univ P.incl) m (regular ρ e Set.univ f)) (v : V) :
    regular ρ e Set.univ (right f (P.lift v) - f) =
    horizontal law Set.univ P.incl v (regular ρ e Set.univ f) := by
  have move : moves law (P.incl v) (regular ρ e Set.univ f) := moving_test ρ law f _
  apply LinearMap.ext
  intro φ
  have eq := move.increment (derivative_bounded P ρ law hf v) (m := m)
    ((h.field v).power v) φ
  rw [right_pair,one_smul] at eq
  rw [map_sub,LinearMap.sub_apply]
  exact eq

variable [IsOpenPosMeasure ρ] [FiniteDimensional ℝ L]

theorem constant_increment (gen : generates P) (hf : LipschitzWith K f)
    (h : killed (horizontal law Set.univ P.incl) m (regular ρ e Set.univ f)) (v : V) (x : G) :
    f (x * P.lift v) - f x = f (P.lift v) - f 1 := by
  let g := right f (P.lift v) - f
  have hg : killed (horizontal law Set.univ P.incl) m (regular ρ e Set.univ g) := by
    unfold g
    rw [regular_increment hf h]
    exact h.field v
  have fixed (a : V) : right g (P.lift a) = g := regular_injective ρ (e := e)
    (bounded_invariant ⟨_,difference_bound hf (P.lift v)⟩ hg a)
  have eq := gen.constant (f := g) (fun a y => DFunLike.congr_fun (fixed a) y) x
  simpa only [g,_root_.sub_apply,right_apply,one_mul] using eq

end Weak
end QINilpotent.PaperII
