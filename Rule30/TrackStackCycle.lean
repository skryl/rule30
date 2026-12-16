import Rule30.TrackStackBit

namespace Rule30.TrackStack
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackCable (Count Line Regular divide atSite)

def wrap (p : Bits) (t : Nat) : Message := ⟨p t,false⟩

structure UnitState (P : CTS.Program) where
  phase : Fin P.size
  line : Line
  slots : Nat

/-- The number of allocated cells from the current site through
the end of the unconsumed length. A blank at the front means stop. -/
def Cycle {P : CTS.Program} (p : Bits) (s : Nat) (q : UnitState P) (t : Nat)
    (r : UnitState P) :=
  0<q.slots ∧ r.phase=turn (P:=P) q.phase ∧
    ∃b c,TrackNext.Pop (wrap p) q.line s b c ∧ r.line=divide q.line c ∧
      (let w := if b then P.rules q.phase else []
       Commit r.line c (q.slots-1) w t ∧ r.slots=q.slots-1+w.length)

variable {P : CTS.Program} {s t m j c : Nat} {p : Bits} {q r v : UnitState P}

theorem Cycle.unique (x : Cycle p s q t r) (y : Cycle p s q m v) :
    t=m ∧ r=v := by
  obtain ⟨_,a,b,i,f,u,h,l⟩ := x
  obtain ⟨_,z,d,k,g,w,o,e⟩ := y
  obtain ⟨rfl,rfl⟩ := f.unique g
  rw [u] at h;rw [w] at o
  refine ⟨h.unique o,?_⟩
  cases r;cases v
  simp only at a z u w l e
  congr <;> first | exact a.trans z.symm | exact u.trans w.symm | exact l.trans e.symm

theorem selected {u : Word} (h : u≠[]) {L : Line} {b : Bool} {w : Word}
    (g : Regular L u j s) (m : j%3=0) (e : epoch u+s=launch j (b::w)) :
    ∃d,TrackNext.Pop (wrap (tape u)) L s b d ∧ s<d ∧ epoch u+d=launch (j+3) w ∧
      Regular (divide L d) u (j+3) d := by
  obtain ⟨d,v⟩ := TrackNext.selected h g m e
  exact ⟨d,v⟩

end Rule30.TrackStack
