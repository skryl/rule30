import Rule30.DoublePortCore

/-!
Read A from four individual spacetime cells, B on ray 1, and C
on ray 0. The last update of ray 1 uses the OR of its two live
neighbours. The separate single-cell comparisons change only a
launch word. The ordinary evolution has no external inputs.
-/
namespace Rule30.Double
open Rotor.Front.Pair.Compass.Four (sweep)

namespace Port

set_option maxRecDepth 3000
set_option maxHeartbeats 2000000

theorem taps (u : Port) :
    u.code.testBit 10=u.a.val.testBit 0 ∧
    u.code.testBit 7=u.a.val.testBit 1 ∧
    (sweep 1 u.code 19).testBit 4=u.a.val.testBit 2 ∧
    (sweep 1 u.code 10).testBit 2=u.a.val.testBit 3 ∧
    (sweep 1 u.code 27).testBit 0=u.q := by
  revert u
  apply all
  decide +kernel

theorem gate (u : Port) :
    let w := sweep 1 u.code 63
    w.testBit 1=u.p ∧
    w.testBit 2=(u.a.val.testBit 1 ^^ u.a.val.testBit 3) ∧
    w.testBit 3=decide (u.a.val%8≠0) ∧
    (w.testBit 2 || w.testBit 3)=decide (u.a≠0) := by
  revert u
  apply all
  decide +kernel

/-- These are the two interpretations of changing bit 1 alone.
On the direct phases, C starts the same and ends different.
On the remaining phases, C starts different and ends the same. -/
def otherB (u : Port) : Port := ⟨u.a,!u.p,u.q ^^ !(direct u.a)⟩

theorem select (u : Port) :
    u.otherB.code=(u.code ^^^ 2) ∧
    u.otherB.next.a=u.next.a ∧ u.otherB.next.p=(!u.next.p) ∧
    u.otherB.next.q=(u.next.q ^^ direct u.a) := by
  revert u
  apply all
  decide +kernel

theorem phases (a : Fin 16) :
    direct a=decide (a.val=0 ∨ a.val=2 ∨ a.val=3 ∨ a.val=4 ∨
      a.val=6 ∨ a.val=7 ∨ a.val=9 ∨ a.val=13) := by
  revert a
  decide +kernel

/-- A second comparison. At even B, replacing A=0 by A=8
requires just one cell. Both parity writes reverse. -/
theorem high (q : Bool) :
    let u : Port := ⟨0,false,q⟩
    let v : Port := ⟨8,false,q⟩
    v.code=(u.code ^^^ 4) ∧ v.next.p=(!u.next.p) ∧ v.next.q=(!u.next.q) := by
  cases q <;> decide +kernel

theorem c_only (u : Port) :
    let v := {u with q := !u.q}
    v.code=(u.code ^^^ 1) ∧ v.next.a=u.next.a ∧
    v.next.p=u.next.p ∧ v.next.q=(!u.next.q) := by
  revert u
  apply all
  decide +kernel

end Port

namespace State

theorem gate (s : State) :
    let w := sweep 1 s.code 63
    w.testBit 1=s.p ∧
    w.testBit 2=(s.a.val.testBit 1 ^^ s.a.val.testBit 3) ∧
    w.testBit 3=decide (s.a.val%8≠0) ∧
    (w.testBit 2 || w.testBit 3)=decide (s.a≠0) :=
  s.port.gate

theorem parities (s : State) :
    s.next.p=(s.p ^^ decide (s.a≠0)) ∧
    s.next.q=(s.q ^^ spend s.a s.b) := by
  exact ⟨congrArg Port.p s.advance,congrArg Port.q s.advance⟩

theorem same_residues {s r : State} :
    s.code=r.code ↔ s.a=r.a ∧ s.p=r.p ∧ s.q=r.q := by
  constructor
  · intro h
    have c (u : State) : (sweep 1 u.code 27).testBit 0=u.q := u.port.taps.2.2.2.2
    exact ⟨a_of_code h,by rw [← s.read.2,h,r.read.2],by rw [← c s,h,c r]⟩
  rintro ⟨a,b,c⟩
  simp only [code,port,a,b,c]

end State
end Rule30.Double
