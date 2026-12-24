import Rule30.LampStopCarrier29RailLockOpen

/-! The input to the rigidity test occurs on an actual periodic Rule 30 row. -/
namespace Rule30.LampStop.Carrier29.RailLock
set_option Elab.async false

open Ruler (frame)

namespace Wave

def face : Nat → Face
  | 0 => first
  | j+1 => next (face j) (rail.testBit j)

set_option maxRecDepth 32000
set_option maxHeartbeats 300000000

theorem turns : face 293=rotated := by decide +kernel

theorem allClosed : ∀j : Fin 293,wraps (face j.val)=true := by decide +kernel

theorem advance (s : Face) (e : wraps s=true) (b : Bool) (t : Nat) :
    let r := read s (t%58)
    let u := read (next s b) (t%58)
    let v := read (next s b) ((t+1)%58)
    v.1=(u.1 ^^ r.2) ∧ u.2=(u.1 || r.1) := by
  dsimp only [read,next]
  refine ⟨?_,Nat.testBit_or ..⟩
  rw [forward _ _ (by omega),forward _ _ (by omega),←tick s b (by omega)]
  by_cases h : t%58=57
  · rw [show (t+1)%58=0 by omega,h,base]
    exact ((close s b).mp e).symm
  rw [show (t+1)%58=t%58+1 by omega]

def offset (r : Int) := (r%293).toNat
def phase (r : Int) := ((9*(r/293))%58).toNat
def signal (r : Int) (t : Nat) := read (face (offset r)) ((phase r+t)%58)

theorem across (r : Int) (t : Nat) :
    signal (r+1) t=read (face (offset r+1)) ((phase r+t)%58) := by
  unfold signal
  by_cases g : offset r=292
  · have h : offset (r+1)=0 := by unfold offset at *;omega
    have y : ∀j : Fin 58,read rotated j.val=read first ((j.val+9)%58) := by decide +kernel
    rw [g,h,face,show 292+1=293 by rfl,turns]
    have z := y ⟨(phase r+t)%58,by omega⟩
    rw [show (phase (r+1)+t)%58=((phase r+t)%58+9)%58 by
      unfold phase;unfold offset at g;omega]
    exact z.symm
  rw [show offset (r+1)=offset r+1 by unfold offset at *;omega,
    show phase (r+1)=phase r by unfold phase;unfold offset at g;omega]

theorem gate (r : Int) (t : Nat) :
    (signal (r+1) (t+1)).1=((signal (r+1) t).1 ^^ (signal r t).2) ∧
    (signal (r+1) t).2=((signal (r+1) t).1 || (signal r t).1) := by
  rw [across,across,face,←Nat.add_assoc]
  exact advance (face (offset r)) (allClosed ⟨offset r,by unfold offset;omega⟩)
    (rail.testBit (offset r)) (phase r+t)

def row : Row := fun i => (signal (-i) 0).1

theorem evolves (i : Int) (t : Nat) : frame row t i=(signal (-i) t).1 := by
  induction t generalizing i with
  | zero => rw [Ruler.origin];rfl
  | succ t ih =>
    have h := (gate (-(i+1)) t).1
    have c := (gate (-(i+1+1)) t).2
    rw [show -(i+1)+1= -i by omega] at h
    rw [show -(i+1+1)+1= -(i+1) by omega] at c
    have f := update row (i+1) t
    rw [Int.add_sub_cancel] at f
    rw [f,port,ih,ih,ih,h,c]

theorem correct (i : Int) (t : Nat) : port row i t=signal (-i) t := by
  have h := (gate (-(i+1)) t).2
  rw [show -(i+1)+1= -i by omega] at h
  rw [port,evolves,evolves,←h]

theorem realized : Seen row 0 first := by
  constructor
  · intro j h
    have r := Nat.pow_le_pow_right (by decide : 0<2) h
    exact Prod.ext (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : first.high<2^58) r))
      (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : first.any<2^58) r))
  intro t
  rw [correct,signal,show offset (-0)=0 by decide,show phase (-0)=0 by decide,Nat.zero_add,face]

theorem spatial (i : Int) : row (i+16994)=row i := by
  unfold row signal
  rw [show offset (-(i+16994))=offset (-i) by unfold offset;omega,
    show phase (-(i+16994))=phase (-i) by unfold phase;omega]

theorem temporal (i : Int) : Cyclic row i := by
  intro t
  rw [evolves,evolves,signal,signal,←Nat.add_assoc,Nat.add_mod_right]

end Wave

end Rule30.LampStop.Carrier29.RailLock
