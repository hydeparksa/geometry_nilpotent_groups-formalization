module

public import QINilpotent.PaperI.KernelList.Inputs

/-! Physical estimates restrict to all chosen letters. A primitive on the
whole list restricts in particular to the designated line. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Kernels
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Geometry Ordered
open scoped Classical ENNReal
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {f : Dual ℝ U → G → Hilbert μ}
    {c k : ℕ} (C : CentralFiltration e c)
    {N : Submodule ℝ L} {P : L →ₗ[ℝ] U} {D J : Subgroup G}
    {α : Type*} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : Geometry.Free.Model V k) (v : Basis α ℝ V) (X : α → L) (le : c ≤ k)
    (hx : ∀ a, X a ∈ N)
    (h : Inputs T e S N P D J f) {n : ℕ} (A : Diagonal T (Fin n))

include hx h

theorem regular_on (onD : e.matches D N) :
    let r := W.hom C le (v.constr ℝ X)
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 / 2 ∧
      ∀ j a, RayPower W.e (fun g p => size p (f (A.x j) (r g))) (W.i (v a)) t := by
  intro r
  obtain ⟨t,t₀,t₁,reg⟩ := h.rates.regular
  rw [h.rad] at reg
  refine ⟨t,t₀,t₁,fun j a => ?_⟩
  apply (power_on_letter C W v X le (w := fun g p => size p (f (A.x j) g)) a).mpr
  exact (reg _ (A.x_annihilates j)).ray onD (hx _) t₀

theorem measured_on (onJ : e.matches J (N ⊓ T.first.comap P))
    (p : Fin n → α) (square : ∀ j, P (X (p j)) = A.s j) :
    let r := W.hom C le (v.constr ℝ X)
    ∀ j l, RayPower W.e (fun g z => size z (f (A.p l) (r g))) (W.i (v (p j))) (17/24) := by
  intro r j l
  have act : X (p j) ∈ N ⊓ T.first.comap P := by
    refine ⟨hx _,?_⟩
    change P (X _) ∈ T.first
    rw [square]
    exact A.s_mem j
  apply (power_on_letter C W v X le (w := fun g z => size z (f (A.p l) g)) _).mpr
  exact (h.rates.measured _ (A.p_annihilates l) (17/24) (by norm_num)).ray onJ act (by norm_num)

theorem exclusion_on {d : U} (y : α) (hy : P (X y) = d)
    (ex : NoPrimitive e S N P T d f) :
    let r := W.hom C le (v.constr ℝ X)
    ∀ j, (∃ z : Hilbert μ, PolyMoments μ z ∧
      ∀ g, f (A.x j) (r g) = (action S r).T g z - z) → False := by
  intro r j hh
  obtain ⟨z,hz,hg⟩ := hh
  have a : A.x j ∈ (radical T).dualAnnihilator := by
    rw [h.rad]
    exact A.x_annihilates j
  have kill := ex (X y) (hx y) hy _ a ⟨z,hz,fun t => by
    rw [← W.letter C le v X y t]
    exact hg _⟩
  have b := A.xe j j
  rw [kill,LinearMap.zero_apply,ite_eq_left rfl] at b
  exact zero_ne_one b

end Kernels

end QINilpotent.PaperI
