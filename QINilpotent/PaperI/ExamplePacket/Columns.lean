module

public import QINilpotent.PaperI.ExampleCascade.Growth

/-! The actual and frozen columns in the probability Hilbert space, with the old partial sums and their exact strong derivatives. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

open Examples.Lattice (Ω)
open scoped RealInnerProductSpace

def Row (l : Dual ℝ Plane) := ∀ x, ‖l x‖ ≤ ‖x‖

theorem row₁ : Row π₁ := fun x => norm_fst_le x
theorem row₂ : Row π₂ := fun x => norm_snd_le x

namespace Law
variable {P : Schedule} (L : Law P)


noncomputable def d (i : ℕ) := L.profile.displacement i
noncomputable def p (i : ℕ) (v : V) := L.profile.velocity i v
noncomputable def d₀ (i : ℕ) (l : Dual ℝ Plane) := scalar L.μ (fun s => l (P.lead i s))
noncomputable def p₀ (i : ℕ) (v : V) (l : Dual ℝ Plane) := scalar L.μ (fun s => l (P.frozen i v s))
noncomputable def total (i : ℕ) (l : Dual ℝ Plane) := ∑ k ∈ Finset.range i, L.d k l
noncomputable def sum (i : ℕ) (v : V) (l : Dual ℝ Plane) := ∑ k ∈ Finset.range i, L.p k v l

theorem actual (i : ℕ) (v : V) (l : Dual ℝ Plane) :
    L.T.S.HasD e v (L.d i l) (L.p i v l) := L.profile.hasD i v l

theorem first (i : ℕ) (v : V) (l : Dual ℝ Plane) :
    L.T.S.HasD e v (L.d₀ i l) (L.p₀ i v l) :=
  System.Along.hasD (T := L.T) (fun s => by
    rw [L.shift]
    exact l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (P.derivative₀ i v s))
    ((planeField (P.cont_lead i)).row l) ((planeField (P.cont_frozen i v)).row l)

theorem total_diff (i : ℕ) (v : V) (l : Dual ℝ Plane) :
    L.T.S.HasD e v (L.total i l) (L.sum i v l) := L.profile.expansion.derivative i v l

theorem d_ae (i : ℕ) (l : Dual ℝ Plane) :
    ⇑(L.d i l) =ᵐ[L.μ] fun s => l (P.packet i s) :=
  ((L.profile.value _).row l).rep _

theorem p_ae (i : ℕ) (v : V) (l : Dual ℝ Plane) :
    ⇑(L.p i v l) =ᵐ[L.μ] fun s => l (P.rate i v s) :=
  ((L.profile.slope _ _).row l).rep _

theorem d₀_ae (i : ℕ) (l : Dual ℝ Plane) :
    ⇑(L.d₀ i l) =ᵐ[L.μ] fun s => l (P.lead i s) :=
  ((planeField (P.cont_lead i)).row l).rep _

theorem p₀_ae (i : ℕ) (v : V) (l : Dual ℝ Plane) :
    ⇑(L.p₀ i v l) =ᵐ[L.μ] fun s => l (P.frozen i v s) :=
  ((planeField (P.cont_frozen i v)).row l).rep _

theorem total_ae (i : ℕ) (l : Dual ℝ Plane) :
    ⇑(L.total i l) =ᵐ[L.μ] fun s => l (∑ k ∈ Finset.range i, P.packet k s) := by
  induction i with
  | zero =>
    simp only [total,Finset.range_zero,Finset.sum_empty,map_zero]
    exact Lp.coeFn_zero _ _ _
  | succ i h =>
    rw [show L.total (i+1) l = L.total i l + L.d i l from Finset.sum_range_succ _ _]
    filter_upwards [Lp.coeFn_add (L.total i l) (L.d i l),h,L.d_ae i l] with s h₁ h₂ h₃
    rw [h₁,Pi.add_apply,h₂,h₃,Finset.sum_range_succ,map_add]

end Law

end QINilpotent.PaperI.Examples.Pulse
