module

public import QINilpotent.PaperI.TransportPairs.Short
public import QINilpotent.PaperI.TransportPositive.Theorem
public import QINilpotent.PaperI.TransportShort.Marked

/-! A stationary primitive gives a bounded row. At a trace list the mixed rows thus supply the inner block, while each outside strip pairs a regular and a one-sided row. -/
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

noncomputable def rowSize (f : Dual ℝ U → G → Hilbert μ)
    (l : Dual ℝ U) (g : G) (p : ℝ≥0∞) := size p (f l g)

theorem power_zero (P : Spatial S) {l : Dual ℝ U}
    (h : ∃ p : Hilbert μ, PolyMoments μ p ∧ ∀ g ∈ J, S.T g p - p = f l g) :
    PowerOn J (rowSize f l) 0 := by
  obtain ⟨p,hp,e⟩ := h
  intro K _
  refine ⟨_,hp.allowance.add hp.allowance,fun n _ g _ q hq ht => ?_⟩
  change size q (f l g.val) ≤ (size q p + size q p) * (n:ℝ)^(0:ℝ)
  rw [← e _ g.property,Real.rpow_zero,mul_one]
  have h' : Good p := hp
  have b := ((h'.shift P g.val).bound.sub h'.bound).le q hq ht
  rwa [P.size_eq] at b

variable [FiniteDimensional ℝ U]

theorem trace_short (P : Spatial S) (le : radical T ≤ B)
    (h : Result T B S J f (rowSize f)) :
    ∀ i ∈ B, T.T i ∈ shortPairs (fun l => PowerOn J (rowSize f l)) := by
  intro i hi
  obtain ⟨a,ha,ha',r⟩ := h.regular
  let b := ((1/2:ℝ) + (1-a))/2
  have hb : 1/2 < b := by unfold b; linarith
  exact short_of_readings (cost := fun l => PowerOn J (rowSize f l)) le
    (fun _ hy => mixed_row T B hi hy) (second_row T B hi) ha (by linarith : 0 ≤ b)
    (le_refl 0) r (fun l hl => power_zero P (h.primitive l hl))
    (fun l hl => h.second l hl b hb) ha' (by norm_num) (by unfold b; linarith)

theorem Short.mixed_zero (h : Short T ρ S D f (rowSize f)) (P : Spatial S)
    (le : radical T ≤ B) (stable : Stable ρ B) (r : Result T B S (D B) f (rowSize f)) :
    mixed T B = ⊥ :=
  bot_unique fun l hl => (Submodule.mem_bot ℝ).mpr
    (h B B stable stable (trace_short P le r) l hl (r.primitive l hl))

variable [AddCommGroup L] [Module ℝ L] {N : Submodule ℝ L} {m : L →ₗ[ℝ] U}

def TraceBounds (T : Triple U ℝ) (ρ : L → Module.End ℝ U) (N : Submodule ℝ L)
    (m : L →ₗ[ℝ] U) (S : Action G (Hilbert μ)) (D : Submodule ℝ U → Subgroup G)
    (f : Dual ℝ U → G → Hilbert μ) :=
  ∀ B : Submodule ℝ U, radical T ≤ B → Stable ρ B →
    ∀ {ι : Type} [Fintype ι] (X : ι → L),
      Submodule.span ℝ (Set.range X) = N ⊓ B.comap m → Traces.Condition T (m ∘ X) →
      Result T B S (D B) f (rowSize f)

theorem Short.traces (h : Short T ρ S D f (rowSize f)) (P : Spatial S)
    (r : TraceBounds T ρ N m S D f) : TraceVanishes T ρ N m :=
  fun B le stable _ _ X sp con => h.mixed_zero P le stable (r B le stable X sp con)

theorem pr_positive [FiniteDimensional ℝ L] (h : Short T ρ S D f (rowSize f)) (P : Spatial S)
    (r : TraceBounds T ρ N m S D f) (comp : Compatible T ρ) (onto : ∀ u, ∃ x ∈ N, m x = u) :
    Reduced T ∧ ∃ d, Definite T d :=
  ⟨(h.traces P r).reduced comp,(h.traces P r).positive comp onto⟩

end QINilpotent.PaperI.Transport
