import Rule30.Quad.GliderRhythmField

/-!
At a fixed handover time determined by the width alone, the terminal
block presents the pulse exactly when the incoming bit and the entire
operand are zero. On every other input it is still on the idle clock
at that time. The following gate accepts either physical state.
-/
namespace Rule30.Quad.Glider.Rhythm
open Packet Ruler

def Working (x : Row) (j : Int) (w : List Bool) :=
  Field x j 37 w ∧ Has x (edge j w) 1548 channel

def service (w : List Bool) := 2087+1886*w.length

def lag (q : Bool) (w : List Bool) := q.toNat+Delay.count w

def result (q : Bool) (w : List Bool) := decide (lag q w=0)

theorem nor (q : Bool) (w : List Bool) :
    result q w=(!(q || decide (0<Delay.count w))) := by
  by_cases h : Delay.count w=0
  · cases q <;> simp [result,lag,h]
  cases q <;> simp [result,lag,h,show 0<Delay.count w by omega]

variable {x : Row} {j : Int} {q : Bool} {w : List Bool}

theorem Working.full (h : Working x j w) (a : Key x (edge j w+1548) q) :
    let t := service w+46*lag q w
    Quiet x j 42 t ∧ Has (frame x t) j 20 0x7d57 := by
  obtain ⟨quiet,mark⟩ := travel h.2 a
  obtain ⟨pre,ready⟩ := h.1.wait (align quiet (by decide))
  have reset : (37+transit q)%46=0 := by unfold transit;omega
  have target : Field (frame x (transit q)) j 0 w := by
    refine ⟨?_,ready.2.cycle reset⟩
    rw [show tile 0=tile (37+transit q) by unfold tile;rw [reset]]
    exact ready.1
  obtain ⟨rest,done⟩ := target.pulse mark
  have e : service w+46*lag q w=transit q+(Delay.elapsed w+928) := by
    unfold service lag transit Delay.elapsed Delay.units
    omega
  dsimp only
  rw [e,add]
  exact ⟨pre.append (align rest (by omega)),done⟩

theorem Working.gate (h : Working x j w) (a : Key x (edge j w+1548) q) :
    Quiet x j 42 (service w) ∧ Port (frame x (service w)) j (result q w) := by
  obtain ⟨idle,done⟩ := h.full a
  refine ⟨fun i hi => idle _ (by omega),?_⟩
  by_cases e : lag q w=0
  · rw [result,decide_eq_true e]
    rw [e,Nat.mul_zero,Nat.add_zero] at done
    exact done
  rw [result,decide_eq_false e]
  intro i hi
  rw [←add,show rail (13+i)=rail (42+(service w+i)) by unfold rail service;congr 2;omega]
  exact idle _ (by omega)

end Rule30.Quad.Glider.Rhythm
