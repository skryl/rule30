import Rule30.DrumPitchCarryTape

/-! Autonomous slot-to-slot Rule 30 recurrence, preserving an infinite script. A zero pin remains zero under every future policy. -/
namespace Rule30.DrumPitch.Carry
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Penta

def state (p : Policy) (q b : Bool) : Nat → Bool × Bool
  | 0 => (q,b)
  | j+1 =>
    let s := state p q b j
    (update (p j).2 s.1 s.2,bit (p j).1 s.1 s.2)

def due (n j : Nat) := span n*j
def issue (n j k : Nat) (r : Bool) := due n j+(5*k+col r)

variable {p : Policy} {x : Row} {n j k : Nat} {q b c : Bool}

theorem Live.left (h : Live p n j x q b) (i : Int) (hi : i<0) : x i=west p n j i :=
  (h (-i).toNat).tape i (by have z := enough p n j (-i).toNat;omega) hi

theorem Live.entrance (h : Live p n j x q b) :
    Held x (script n (p j).1 (p j).2++[]) 20 (feed q b) := h 1

theorem Live.arrival (h : Live p n j x q b) : x 11=b :=
  (h.entrance.data 11 (by decide)).symm.trans (feedBit q b)

theorem Live.packet (h : Live p n j x q b) : phaseAt x (Tern.phase q) :=
  phaseIn (b:=b) h.entrance.data

theorem Live.show (h : Live p n j x q b) (l : k≤n) (r : Bool) :
    probe (stepBy x (5*k+col r))=bit r q b := by
  have z := h.entrance
  rw [script,List.append_assoc] at z
  exact showLamp l z r

theorem Live.inside (h : Live p n j x q b) (i : Nat) (l : i<5*(n+1)) :
    Block (stepBy x i) (if i=0 then b else false) := by
  have z := h.entrance
  rw [script,List.append_assoc] at z
  exact within (s:=Tern.phase q) z l

theorem Live.next (h : Live p n j x q b) :
    Live p n (j+1) (stepBy x (span n)) (update (p j).2 q b) (bit (p j).1 q b) := by
  intro m
  have z := h (m+1)
  rw [tape] at z
  exact slot z

theorem Live.epoch (h : Live p n 0 x q b) (m : Nat) :
    Live p n m (stepBy x (due n m)) (state p q b m).1 (state p q b m).2 := by
  induction m with
  | zero => rw [due,Nat.mul_zero,stepBy_zero];exact h
  | succ m ih =>
    rw [due,Nat.mul_succ,stepBy_add]
    exact ih.next

theorem Live.trial (h : Live p n j x (trialQ (p j).1 c) (trialB (p j).1 c)) (l : k≤n) :
    Live p n (j+1) (stepBy (reverse (stepBy x (5*k+col (p j).1))) (leftBlocks n k (p j).1))
      (update (p j).2 (trialQ (p j).1 (!c)) (trialB (p j).1 (!c))) (!c) := by
  intro m
  have z := h (m+1)
  rw [tape] at z
  have a := altered z l
  rw [result,trialBit] at a
  exact a

theorem Live.silent (h : Live p n j x q false) (d : Nat) :
    Live p n (j+d) (stepBy x (due n d)) q false := by
  induction d with
  | zero => rw [due,Nat.mul_zero,stepBy_zero];exact h
  | succ d ih =>
    rw [due,Nat.mul_succ,stepBy_add,← Nat.add_assoc]
    simpa [update,bit,due] using ih.next

end Rule30.DrumPitch.Carry
