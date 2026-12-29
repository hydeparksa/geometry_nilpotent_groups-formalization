module

public import QINilpotent.PaperI.EstimateChain.Filtration

/-! A leading coefficient in degree n is an element p of P for which Zⁿp
belongs to the given invariant space modulo lower powers. The sets of
possible coefficients increase in both arguments. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set PaperII


open PaperII.FiniteType

namespace Chain

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
    {A B : Set (End ℂ M)} {Z T : End ℂ M} {P U V : Submodule ℂ M}
    {s : Set M} {x : M} {n : ℕ}

noncomputable def lead (Z : End ℂ M) (P : Submodule ℂ M) (n : ℕ) (U : Submodule ℂ M) :
    Submodule ℂ M := P ⊓ (U ⊔ lower Z P n).comap (Z^n)

theorem mem_lead : x ∈ lead Z P n U ↔ x ∈ P ∧ (Z^n) x ∈ U ⊔ lower Z P n := Iff.rfl

theorem lead_mono (Z : End ℂ M) (P : Submodule ℂ M) (n : ℕ) :
    Monotone (lead Z P n) := fun _ _ h =>
  inf_le_inf_left _ (Submodule.comap_mono (sup_le_sup_right h _))

theorem lead_increasing (P : Submodule ℂ M) (hU : Invariant (insert Z A) U) :
    Monotone (fun n => lead Z P n U) := by
  apply monotone_nat_of_le_succ
  intro j p hp
  obtain ⟨hp,h⟩ := mem_lead.mp hp
  obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp h
  refine mem_lead.mpr ⟨hp,Submodule.mem_sup.mpr ⟨_,hU.new hu,_,lower_step hv,?_⟩⟩
  rw [← map_add,eq,pow_succ',mul_apply_eq_comp]

theorem lead_invariant (hZ : Normalises A Z) (hP : Invariant A P)
    (hU : Invariant A U) (n : ℕ) : Invariant A (lead Z P n U) := by
  intro T hT p hp
  obtain ⟨hp,h⟩ := mem_lead.mp hp
  obtain ⟨inv,comm⟩ := lower_invariant hZ hP n
  have a := (hU.sup inv) T hT _ h
  have b : T ((Z^n) p) - (Z^n) (T p) ∈ U ⊔ lower Z P n :=
    Submodule.mem_sup_right (comm T hT _ hp)
  exact mem_lead.mpr ⟨hP T hT p hp,by
    simpa only [sub_sub_cancel] using (U ⊔ lower Z P n).sub_mem a b⟩

/-- Two nested spaces with the same leading coefficients agree in each
filtered piece. -/
theorem equal_on_lower (sub : V ≤ U) (h : ∀ j, lead Z P j U ≤ lead Z P j V)
    (hx : x ∈ lower Z P n) (hu : x ∈ U) : x ∈ V := by
  induction n generalizing x with
  | zero =>
    rw [lower,Submodule.mem_bot] at hx
    rw [hx]
    exact V.zero_mem
  | succ n ih =>
    obtain ⟨y,hy,p,hp,rfl⟩ := lower_split hx
    have top : p ∈ lead Z P n U := by
      refine mem_lead.mpr ⟨hp,Submodule.mem_sup.mpr ⟨_,hu,_,(lower Z P n).neg_mem hy,?_⟩⟩
      abel
    obtain ⟨v,hv,z,hz,eq⟩ := Submodule.mem_sup.mp (mem_lead.mp (h n top)).2
    rw [← eq,add_left_comm] at hu ⊢
    have low : y+z ∈ U := by
      simpa only [add_sub_cancel_left] using U.sub_mem hu (sub hv)
    exact V.add_mem hv (ih ((lower Z P n).add_mem hy hz) low)

end Chain

end QINilpotent.PaperI.Estimates
