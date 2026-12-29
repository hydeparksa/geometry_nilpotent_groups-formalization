module

public import QINilpotent.PaperI.TransportInner.Infima
public import QINilpotent.PaperI.TransportInner.Commute
public import QINilpotent.PaperI.TransportEqual.Complex
public import QINilpotent.PaperI.PowerAdapted.Span

/-! Paper I §12. Positivity, equality of the regular power infima, exclusion, and commutation for an inner system satisfying the strict and trace estimates. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
universe u
variable {L Ω : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {N : Submodule ℝ L} {m : L →ₗ[ℝ] U} {f : Dual ℝ U → G → Hilbert μ}
    {c k : ℕ} {C : CentralFiltration e c}
    {D J K : Subgroup G} {s b t : ℝ} {d : U} {Y : L} {l : Dual ℝ U}

open Loops
variable {ρ : L → Module.End ℝ U} {A : Submodule ℝ U → Subgroup G}

structure Outcome (e : ExpChart G L) (S : Action G (Hilbert μ)) (N : Submodule ℝ L)
    (m : L →ₗ[ℝ] U) (T : Triple U ℝ) (ρ : L → Module.End ℝ U)
    (D K J : Subgroup G) (f : Dual ℝ U → G → Hilbert μ) : Prop where
  positive : ∃ d, Definite T d
  reduced : Reduced T
  rates : Ordered.Rates T D J (rowSize f)
  regular : regularCost T K (rowSize f) = regularCost T J (rowSize f)
  infima : ∀ d, Definite T d → ∀ Y ∈ N, m Y = d →
    ∀ l ∈ (radical T).dualAnnihilator,
      threshold (RayPower e (rowSize f l) Y) = threshold (PowerOn K (rowSize f l)) ∧
      threshold (PowerOn K (rowSize f l)) = threshold (PowerOn J (rowSize f l))
  zero : ∀ d, Definite T d → Ordered.NoPrimitive e S N m T d f
  frame : ∀ d, Definite T d → ∃ (n : ℕ) (F : Frame T (Fin n)), F.d = d
  action : ∀ a x, ρ a x ∈ radical T

variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]

theorem InnerLists.transport (h : InnerLists C S N m T f k)
    (P : Spatial S) (compat : Compatible T ρ)
    (short : Short T ρ S A f (rowSize f)) (trace : TraceBounds T ρ N m S A f)
    (full : e.matches D N) (over : ∀ B, e.matches (A B) (N ⊓ B.comap m))
    (onto : ∀ x, ∃ X ∈ N, m X = x) (len : ∀ l, Length D (rowSize f l))
    (row : RowSize D (rowSize f))
    (regular : ∃ t : ℝ, 0 ≤ t ∧ t < 1/2 ∧ prices T D (rowSize f) t)
    (passive : ∃ a : ℝ, 0 ≤ a ∧ a < 1/3 ∧ prices T (A T.first) (rowSize f) a) :
    Outcome e S N m T ρ D (A T.first) (A (radical T)) f := by
  obtain ⟨red,d,hd⟩ := pr_positive short P trace compat onto
  obtain ⟨ι,inst,X,sp,cond⟩ := over_radical T N m
  have old := trace _ le_rfl compat.regular X sp cond
  have reg := over (radical T)
  have sub : A (radical T) ≤ D := subgroup_mono reg full inf_le_left
  have len' := fun l => sub_length (len l) sub
  have rates := h.rates reg red hd len' full (over T.first) onto (row.restrict sub)
    regular passive (fun b hb l hl => old.measured _ hl b hb)
  have zero := fun d (hd : Definite T d) =>
    h.no_primitive red hd short compat.regular reg rates
  have commute := fun d (hd : Definite T d) =>
    h.pr_commute reg red hd rates onto (zero d hd) compat
  obtain ⟨Y,hy,my⟩ := onto d
  exact ⟨⟨d,hd⟩,red,rates,h.regular_infimum reg red hd hy my len' (over T.first) rates,
    fun _ hd _ hy my _ hl => h.infima reg red hd hy my len' (over T.first) rates hl,
    zero,fun d hd => (commute d hd).1,(commute d hd).2⟩

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ U] [IsTopologicalGroup G]
    [FiniteDimensional ℝ L] in
theorem Outcome.diagonal (h : Outcome e S N m T ρ D K J f) :
    ∃ (n : ℕ) (F : Frame T (Fin n)), Ordered.NoPrimitive e S N m T F.d f := by
  obtain ⟨d,hd⟩ := h.positive
  obtain ⟨n,F,eq⟩ := h.frame d hd
  exact ⟨n,F,h.zero _ (eq.symm ▸ hd)⟩

end QINilpotent.PaperI.Transport
