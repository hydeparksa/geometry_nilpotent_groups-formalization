module

public import QINilpotent.PaperI.TransportPairs.Trace
public import QINilpotent.PaperI.OrderedPhysical.Hypotheses

/-! With two radical inputs the inner block vanishes. An improved regular rate below one third therefore makes every pair short on the radical subgroup. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

open Detection Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {A B : Submodule ℝ U}
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] {S : Action G (Hilbert μ)}
    {J : Subgroup G} {D : Submodule ℝ U → Subgroup G}
    {ρ : L → Module.End ℝ U} {f : Dual ℝ U → G → Hilbert μ}

theorem Reduced.inner (red : Reduced T) (i : U) {y : U} (hy : y ∈ radical T) :
    (T.T i).flip y ∈ (radical T).dualAnnihilator :=
  (Submodule.mem_dualAnnihilator _).mpr fun _ hx => red.lrr i hx hy

theorem measured (T : Triple U ℝ) (i y : U) :
    (T.T i).flip y ∈ T.common.dualAnnihilator :=
  (Submodule.mem_dualAnnihilator _).mpr fun x hx => by
    rw [LinearMap.flip_apply,T.skew,T.mem_common.mp hx,neg_zero]

variable [FiniteDimensional ℝ U]

theorem Reduced.short (red : Reduced T) {K : Subgroup G}
    (h : Ordered.Rates T K J (rowSize f)) (i : U) :
    T.T i ∈ shortPairs (fun l => PowerOn J (rowSize f l)) := by
  obtain ⟨a,ha,ha',r⟩ := h.passive
  let b := ((2/3:ℝ) + (1-a))/2
  have hb : 2/3 < b := by unfold b; linarith
  exact short_of_readings (cost := fun l => PowerOn J (rowSize f l)) le_rfl
    (fun _ hy => red.inner i hy) (measured T i) ha (by linarith : 0 ≤ b) ha r r
    (fun l hl => h.measured l hl b hb) (by linarith) (by linarith) (by unfold b; linarith)

theorem Definite.obstruction {d : U} (hd : Definite T d) :
    (radical T).dualAnnihilator ≤ obstruction T ⊤ (radical T) := by
  intro l hl
  apply obstruction_mem.mpr
  intro x hx
  apply (Submodule.mem_dualAnnihilator _).mp hl
  apply (hd.vanish x).mp
  rw [T.skew,hx x (Submodule.mem_top) d (first_le_radical T hd.1),neg_zero]

theorem Short.no_primitive (h : Short T ρ S D f (rowSize f))
    (red : Reduced T) {d : U} (hd : Definite T d) (reg : Stable ρ (radical T))
    {K : Subgroup G} (rates : Ordered.Rates T K (D (radical T)) (rowSize f))
    {l : Dual ℝ U} (hl : l ∈ (radical T).dualAnnihilator)
    (prim : ∃ p : Hilbert μ, PolyMoments μ p ∧ ∀ g ∈ D (radical T), S.T g p - p = f l g) :
    l = 0 :=
  h ⊤ (radical T) (fun _ _ _ => Submodule.mem_top) reg
    (fun i _ => red.short rates i) l (hd.obstruction hl) prim

end QINilpotent.PaperI.Transport
