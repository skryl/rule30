import Rule30.WatchHeadCanalGapList

/-! A twelve-tick western boundary for the marked slot of
a 36-phase cyclic tag system. Phase 10 is the gate and 11 the
readout. Only the incoming detector matters during earlier ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
open Watched.Control (Rail pairs shove push)

def clock (t : Nat) := (767:Nat).testBit (t%12)
def turn (w : Nat) := ((w >>> 1) &&& 2047) ||| ((w &&& 1) <<< 11)
def column : Nat → Nat × Nat
  | 0 => (767,0)
  | i+1 =>
    let p := column i
    (turn p.1 ^^^ (p.1 ||| p.2),p.1)

def field (t i : Nat) := ((column i).1.testBit (t%12),(column i).2.testBit (t%12))
def floor (t i : Nat) := (field t i).1

theorem period (i : Nat) : column (1+i+138)=column (1+i) := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    rw [←Nat.add_assoc,Nat.succ_add,column,ih,column]

private theorem rotate (w t : Nat) :
    (turn w).testBit (t%12)=w.testBit ((t+1)%12) := by
  rw [turn,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
    show 2047=2^11-1 by decide,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft,Nat.testBit_and]
  by_cases h : t%12<11
  · simp [h,show ¬11≤t%12 by omega,show 1+t%12=(t+1)%12 by omega]
  simp [show t%12=11 by omega,show (t+1)%12=0 by omega]

theorem back (t i : Nat) :
    field t (i+1)=push (floor (t+1) i) (field t i) := by
  simp only [field,column,Nat.testBit_xor,Nat.testBit_or,rotate,
    floor,push,localRule]

theorem jump (t i : Nat) : field t (47+i)=field (t+4) (1+i) := by
  induction i generalizing t with
  | zero =>
    have h : ∀ q : Fin 12, field q.val 47=field (q.val+4) 1 := by decide +kernel
    have v := h ⟨t%12,by omega⟩
    simp only [field,Nat.mod_mod,show (t%12+4)%12=(t+4)%12 by omega] at v
    exact v
  | succ i ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc,back,back (t+4),ih,floor,ih,
      show t+1+4=t+4+1 by omega]
    rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
