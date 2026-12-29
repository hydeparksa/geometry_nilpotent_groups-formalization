module

public import QINilpotent.PaperI.MarkGauge.Log
public import Mathlib.MeasureTheory.Function.L2Space

/-! The scalar row convention on an actual measure space. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {Ω U V W : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]

abbrev Hilbert {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) := Lp ℝ 2 μ

def Realises (p : Values U (Hilbert μ)) (x : Ω → U) : Prop :=
  ∀ f, ⇑(p f) =ᵐ[μ] fun ω => f (x ω)

variable {p q : Values U (Hilbert μ)} {x y : Ω → U}

theorem realise (x : Ω → U) (h : ∀ f : Dual ℝ U, MemLp (fun ω => f (x ω)) 2 μ) :
    ∃! p : Values U (Hilbert μ), Realises p x := by
  let z (f : Dual ℝ U) := (h f).toLp _
  have hz (f : Dual ℝ U) : ⇑(z f) =ᵐ[μ] fun ω => f (x ω) := (h f).coeFn_toLp
  let p : Values U (Hilbert μ) := {
    toFun := z
    map_add' := fun f g => Lp.ext (by
      filter_upwards [hz (f+g),hz f,hz g,Lp.coeFn_add (z f) (z g)] with ω a b c d
      rw [a,d,Pi.add_apply,b,c]; rfl)
    map_smul' := fun r f => Lp.ext (by
      filter_upwards [hz (r • f),hz f,Lp.coeFn_smul r (z f)] with ω a b c
      rw [a,RingHom.id_apply,c,Pi.smul_apply,b]; rfl) }
  exact ⟨p,hz,fun q hq => LinearMap.ext fun f => Lp.ext ((hq f).trans (hz f).symm)⟩

namespace Realises

theorem congr (h : Realises p x) (he : x =ᵐ[μ] y) : Realises p y := by
  intro f
  exact (h f).trans (he.mono fun _ eq => congrArg f eq)

theorem eq (h : Realises p x) (k : Realises q x) : p = q :=
  LinearMap.ext fun f => Lp.ext ((h f).trans (k f).symm)

theorem add (h : Realises p x) (k : Realises q y) : Realises (p+q) (fun ω => x ω + y ω) := by
  intro f
  filter_upwards [h f,k f,Lp.coeFn_add (p f) (q f)] with ω a b c
  rw [LinearMap.add_apply,c,Pi.add_apply,a,b,map_add]

theorem sub (h : Realises p x) (k : Realises q y) : Realises (p-q) (fun ω => x ω - y ω) := by
  intro f
  filter_upwards [h f,k f,Lp.coeFn_sub (p f) (q f)] with ω a b c
  rw [LinearMap.sub_apply,c,Pi.sub_apply,a,b,map_sub]

theorem push (h : Realises p x) (f : U →ₗ[ℝ] V) :
    Realises (Mark.push f p) (fun ω => f (x ω)) := fun g => h (g.comp f)

end Realises

end QINilpotent.PaperI.Mark
