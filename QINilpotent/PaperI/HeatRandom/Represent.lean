module

public import QINilpotent.PaperI.HeatRandom.Localise

/-! Localise every compact pairing at a given scale by the same positive factor. This is used only after the estimate for long derivatives has been proved. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set
open MeasureTheory Measure PaperII PaperII.Weak Filter Topology Metric
open scoped SchwartzMap
open Heat

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {W : Raw L Ω}

namespace Localise

def Random (e : ExpChart G L) (μ : Measure Ω) (W : Raw L Ω) : Prop :=
  ∀ n (φ : Kernel e), AEMeasurable (fun o => W n o (asSchwartz φ)) μ

noncomputable def times (r : ℕ → Ω → ℝ) (W : Raw L Ω) : Raw L Ω :=
  fun n o => r n o • W n o

theorem finite (h : Random e μ W) (order : FixedOrder μ W) :
    ∃ r : ℕ → Ω → ℝ, (∀ n o, 0 < r n o) ∧
      ∀ n (φ : Kernel e), MemLp (fun o => r n o * W n o (asSchwartz φ)) 2 μ := by
  obtain ⟨m,hm⟩ := order
  choose d hd using fun φ : Kernel e => (Rapid.unit (asSchwartz φ)).box m
  let size := fun φ => (2+|(0:ℝ)|)^d φ
  have pos (φ) : 0 < size φ := by unfold size; positivity
  have k (n : ℕ) := weight (μ := μ)
    (fun (φ : Kernel e) o => W n o (asSchwartz φ)) size (fun φ => (pos φ).le) (h n)
  have bound (n : ℕ) : ∀ᵐ o ∂μ, ∃ l : ℕ, ∀ φ : Kernel e,
      |W n o (asSchwartz φ)| ≤ (l:ℝ) * size φ := by
    filter_upwards [hm] with o t
    obtain ⟨C,_,g⟩ := t n
    obtain ⟨l,hl⟩ := exists_nat_ge C
    exact ⟨l,fun φ => (g _ _ (pos φ) (hd φ ())).trans
      (mul_le_mul_of_nonneg_right hl (pos φ).le)⟩
  choose r p b using fun n => k n (bound n)
  exact ⟨r,p,b⟩

theorem represent (h : Random e μ W) (order : FixedOrder μ W) :
    ∃ (r : ℕ → Ω → ℝ) (u : Family e μ), (∀ n o, 0 < r n o) ∧ Realised u (times r W) := by
  obtain ⟨r,p,b⟩ := finite h order
  let u := fun n φ => (b n φ).toLp _
  have eq (n) (φ : Kernel e) : ⇑(u n φ) =ᵐ[μ] fun o => r n o * W n o (asSchwartz φ) :=
    (b n φ).coeFn_toLp
  refine ⟨r,fun n => ⟨⟨u n,?_⟩,?_⟩,p,fun n φ => eq n φ⟩
  · intro φ ψ
    apply Lp.ext
    filter_upwards [eq n (φ+ψ),eq n φ,eq n ψ,Lp.coeFn_add (u n φ) (u n ψ)] with o a b c d
    rw [a,d,Pi.add_apply,b,c,asSchwartz_add,map_add,mul_add]
  · intro t φ
    apply Lp.ext
    filter_upwards [eq n (t • φ),eq n φ,Lp.coeFn_smul t (u n φ)] with o a b c
    rw [RingHom.id_apply,a,c,Pi.smul_apply,b,asSchwartz_smul,map_smul,smul_eq_mul,
      smul_eq_mul,mul_left_comm]

end Localise

end QINilpotent.PaperI.Estimates
