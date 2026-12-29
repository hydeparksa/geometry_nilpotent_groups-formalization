module

public import QINilpotent.PaperI.ExampleJets.Product

/-! Pulling back a field in left frames costs at most one order less on the differential of the inner map. -/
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

abbrev FrameMap := V →L[ℝ] V

structure Frame (u : H → H) (B : H → FrameMap) : Prop where
  smooth : Smooth u
  field : Field B
  speed : ∀ {γ : ℝ → H} {t v}, Speed e γ t v → Speed e (u ∘ γ) t (B (γ t) v)

variable {u : H → H} {B : H → FrameMap}

theorem Frame.comp {v : H → H} {C : H → FrameMap} (h : Frame u B) (k : Frame v C) :
    Frame (u ∘ v) (fun x => (B (v x)).comp (C x)) :=
  ⟨h.smooth.comp k.smooth,(h.field.comp k.smooth).bilinear k.field (compL ℝ V V V),
    fun hv => h.speed (k.speed hv)⟩

theorem Frame.chain (h : Frame u B) (hf : Field f) :
    D (f ∘ u) = fun x => (D f (u x)).comp (B x) := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  apply ((hf.comp h.smooth).deriv x v).unique
  simpa only [Function.comp_def,zero_smul,e.zero,mul_one] using!
    hf.along (h.speed (Speed.line e x v 0))

theorem contracted : Contractive (compL ℝ V V E) :=
  fun x y => x.opNorm_comp_le y

theorem Jets.comp (h : Frame u B) (hf : Field f) (j : Jets n a f) (k : Jets (n-1) b B)
    (hb : 1 ≤ b) : Jets n ((2^n * b)^n * a) (f ∘ u) := by
  induction n generalizing E with
  | zero => simpa [Jets.zero] using fun x => j (u x)
  | succ n ih =>
    have h2 : (1:ℝ) ≤ 2^(n+1) := one_le_pow₀ (by norm_num)
    have h1 := one_le_mul_of_one_le_of_one_le h2 hb
    have hk : Jets (n-1) b B := by
      cases n
      · exact k
      exact k.drop
    rw [Jets.succ,h.chain hf]
    refine ⟨fun x => (j.value _).trans (le_mul_of_one_le_left j.nonneg (one_le_pow₀ h1)),?_⟩
    have iu := ih hf.diff j.2 hk
    refine (Jets.bilinear (hf.diff.comp h.smooth) h.field iu k contracted).mono ?_
    have ha := j.nonneg
    have hb' := zero_le_one.trans hb
    calc
      _ = (2^n*b)^(n+1) * a := by ring
      _ ≤ _ := by gcongr <;> norm_num


end QINilpotent.PaperI.Examples.Heis
