import Rule30.DoubleRelayPulseClock

/-! One column eleven cells west of the current opening gives the digit,
the next opening and the end marker. The first thirteen samples depend
only on the digit. The fourteenth is high exactly for a continuing tape. -/
namespace Rule30.Two.Feedback.Five.Watch.Wire.Pulse.Serial
open Rotor.Front Ruler Routing.Op
open OutPort (Digit Armed)
set_option Elab.async false


abbrev Signal := Nat → Bool
def wire (x : Row) (s : Int) : Signal := fun t => run x t (s-11)

def wave (d : Digit) (stop : Bool) : Signal := fun t =>
  if t=13 then !stop else [5084,4392,4956,4520][d.val]!.testBit t

set_option maxHeartbeats 1200000 in
private theorem check (d : Digit) (k : Fin 3) (q u : Bool) (t : Fin 14) :
    (evolve (ext d k q u) t.val).testBit (28-t.val)=wave d (decide (k=2)) t.val := by
  decide +revert +kernel

variable {x : Row} {ds : Tape} {d : Digit} {q : Bool} {m : Nat}

theorem signal (h : At m x (d::ds) q) (t : Nat) (l : t≤13) :
    wire x (site m (d::ds).length) t=wave d ds.isEmpty t := by
  obtain ⟨k,e,z⟩ := envelope h.live
  have r := z t (-11) (by omega) (by omega)
  rw [view,focus,show (-11:Int)+site m (d::ds).length=site m (d::ds).length-11 by omega] at r
  rw [wire,r,←e]
  exact check d k _ _ ⟨t,by omega⟩

def chime (z : Signal) (a : Nat) :=
  z (a+2) && (!z (a+4)) && (!z (a+5)) && z (a+6)

def value (z : Signal) (a : Nat) : Digit :=
  ⟨2*(z (a+1) ^^ z (a+3)).toNat+(!z (a+3)).toNat,by
    have := Bool.toNat_le (z (a+1) ^^ z (a+3))
    have := Bool.toNat_le (!z (a+3))
    omega⟩

def stop (z : Signal) (a : Nat) := !z (a+7)

structure Heard (z : Signal) (a : Nat) (d : Digit) (b : Bool) : Prop where
  yes : chime z a=true
  no : ∀ i<a, chime z i=false
  read : value z a=d
  endBit : stop z a=b

theorem Heard.unique {z : Signal} {a c : Nat} {e : Digit} {b f : Bool}
    (h : Heard z a d b) (g : Heard z c e f) : a=c ∧ d=e ∧ b=f := by
  rcases Nat.lt_trichotomy a c with l|rfl|l
  · exact absurd h.yes (by rw [g.no a l];decide)
  · exact ⟨rfl,h.read.symm.trans g.read,h.endBit.symm.trans g.endBit⟩
  exact absurd g.yes (by rw [h.no c l];decide)

theorem truth (d : Digit) (b : Bool) :
    Heard (wave d b) 6 d b := by
  constructor
  · decide +revert +kernel
  · intro i l
    exact (show ∀ (x : Digit) (y : Bool) (j : Fin 6),chime (wave x y) j.val=false by
      decide +kernel) d b ⟨i,l⟩
  · decide +revert +kernel
  decide +revert +kernel

end Rule30.Two.Feedback.Five.Watch.Wire.Pulse.Serial
