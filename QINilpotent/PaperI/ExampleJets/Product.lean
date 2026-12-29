module

public import QINilpotent.PaperI.ExampleJets.Model

/-! The product rule for left derivatives, with a bound linear in the jet size of each factor. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open scoped ContDiff
open Paths
open scoped NNReal

open ContinuousLinearMap (compL)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

variable {n : ℕ} {a b : ℝ} {f : H → E} {g : H → F}

noncomputable def act (B : E →L[ℝ] F →L[ℝ] A) : E →L[ℝ] (V →L[ℝ] F) →L[ℝ] V →L[ℝ] A :=
  (compL ℝ V F A).comp B


def Contractive (B : E →L[ℝ] F →L[ℝ] A) := ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖

theorem Contractive.flip {B : E →L[ℝ] F →L[ℝ] A} (h : Contractive B) :
    Contractive B.flip := fun x y => (h y x).trans_eq (mul_comm _ _)

theorem Contractive.act {B : E →L[ℝ] F →L[ℝ] A} (h : Contractive B) :
    Contractive (Heis.act B) := by
  intro x y
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [mul_assoc]
  exact (h x (y z)).trans (mul_le_mul_of_nonneg_left (y.le_opNorm _) (norm_nonneg _))

theorem Field.bilinear (hf : Field f) (hg : Field g) (B : E →L[ℝ] F →L[ℝ] A) :
    Field (fun x => B (f x) (g x)) := by
  have hh := B.contDiff.comp hf
  exact hh.clm_apply hg

theorem Field.D_bilinear (hf : Field f) (hg : Field g) (B : E →L[ℝ] F →L[ℝ] A) :
    D (fun x => B (f x) (g x)) =
      fun x => act B.flip (g x) (D f x) + act B (f x) (D g x) := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  apply ((hf.bilinear hg B).deriv x v).unique
  have hh := (B.hasFDerivAt.comp_hasDerivAt _ (hf.deriv x v)).clm_apply (hg.deriv x v)
  simp only [Function.comp_apply,zero_smul,e.zero,mul_one] at hh
  exact hh


theorem Jets.bilinear (hf : Field f) (hg : Field g) (h : Jets n a f) (k : Jets n b g)
    {B : E →L[ℝ] F →L[ℝ] A} (c : Contractive B) :
    Jets n (2^n * a * b) (fun x => B (f x) (g x)) := by
  induction n generalizing E F A a b with
  | zero =>
    rw [pow_zero,one_mul]
    exact fun x => (c _ _).trans (mul_le_mul
      (h.value x) (k.value x) (norm_nonneg _) h.nonneg)
  | succ n ih =>
    rw [Jets.succ,hf.D_bilinear hg B]
    refine ⟨fun x => (c _ _).trans ?_,?_⟩
    · have h2 : (1:ℝ) ≤ 2^(n+1) := one_le_pow₀ (by norm_num)
      exact mul_le_mul ((h.value x).trans (le_mul_of_one_le_left h.nonneg h2)) (k.value x)
        (norm_nonneg _) (mul_nonneg (by positivity) h.nonneg)
    have hu := ih hg hf.diff k.drop h.2 c.flip.act
    have hv := ih hf hg.diff h.drop k.2 c.act
    exact (Jets.add (hg.bilinear hf.diff _) (hf.bilinear hg.diff _) hu hv).mono (by
      exact le_of_eq (by ring))


end QINilpotent.PaperI.Examples.Heis
