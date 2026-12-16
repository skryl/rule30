import Rule30.DrumPitchPortScript
import Rule30.DrumPitchCoordinates

/-! Repeat any finite nonempty program on one autonomous row.
Only the initial pin depends on the starting bit. -/
namespace Rule30.DrumPitch.Port
open DrumMirror.Rail (Held copies code shift shifted)
open Rotor.Front.Pulse (eventuallyRepeats half_period)
open Recurrent (frame)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def west (n : Nat) (p : List Op) : Row := fun i => code (copies (script n p) (-i).toNat) i

def base (n : Nat) (p : List Op) (b : Bool) (tail : Row) : Row := fun i =>
  if i<0 then west n p i else if i<12 then (source 0 b).testBit i.toNat else tail (i-4)

def row (n : Nat) (p : List Op) (b : Bool) (tail : Row) := shift (base n p b tail) (-4)

def cycle (n : Nat) (p : List Op) := period (n+1)*p.length

def state (p : List Op) (b : Bool) : Nat → Bool
  | 0 => b
  | r+1 => eval p (state p b r)

def Ready (n : Nat) (p : List Op) (x : Row) (b : Bool) :=
  ∀ m, Held x (copies (script n p) m) 12 (source 0 b)

variable {n : Nat} {p : List Op} {x : Row} {b : Bool}

theorem enough (n : Nat) (a : 0<p.length) (m : Nat) : m≤(copies (script n p) m).length := by
  have t : 0<3*period (n+1)*p.length := Nat.mul_pos (by unfold period;omega) a
  induction m with
  | zero => omega
  | succ m ih =>
    rw [copies,List.length_append,length]
    omega

theorem supply (n : Nat) (l : 0<p.length) (m : Nat) :
    DrumMirror.Rail.Tape (west n p) (copies (script n p) m) := by
  intro i lo hi
  let r := (-i).toNat
  have a := DrumMirror.Rail.Infinite.fixed (copies (script n p) m) (copies (script n p) r) i lo hi
  have d := DrumMirror.Rail.Infinite.fixed (copies (script n p) r) (copies (script n p) m) i
    (by have z := enough n l r;unfold r at *;omega) hi
  rw [← DrumMirror.Rail.splitCopies] at a d
  rw [Nat.add_comm r m] at d
  exact d.symm.trans a

theorem ready (n : Nat) (l : 0<p.length) (b : Bool) (tail : Row) :
    Ready n p (base n p b tail) b := by
  intro m
  constructor
  · intro i lo hi
    rw [base,if_pos hi]
    exact supply n l m i lo hi
  intro i z
  rw [base,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem Ready.left (h : Ready n p x b) (l : 0<p.length) (i : Int) (hi : i<0) : x i=west n p i :=
  (h (-i).toNat).tape i (by have z := enough n l (-i).toNat;omega) hi

theorem Ready.next (h : Ready n p x b) :
    Ready n p (advance x (cycle n p)) (eval p b) := by
  intro m
  have a : Held x (script n p++copies (script n p) m) 12 (source 0 b) := h (m+1)
  exact runScript a

theorem Ready.epoch (h : Ready n p x b) (r : Nat) :
    Ready n p (advance x (cycle n p*r)) (state p b r) := by
  induction r with
  | zero => rw [Nat.mul_zero];exact h
  | succ r ih =>
    rw [Nat.mul_succ,add,state]
    exact ih.next

theorem location (n : Nat) (p : List Op) (b : Bool) (tail : Row) (k : Nat) :
    stage (row n p b tail) k=advance (base n p b tail) k := by
  funext i
  rw [stage,row,shifted,clock,frame]
  congr 1 <;> omega

theorem periodic (n : Nat) (l : 0<p.length) (b : Bool) (tail : Row) :
    eventuallyRepeats (row n p b tail) := by
  have pl : 0<cycle n p := Nat.mul_pos (by unfold period;omega) l
  apply half_period (39*cycle n p) 0 (57*cycle n p) (-4-57*(cycle n p:Int)) (by omega)
  intro i li
  have e := (ready n l b tail).next.left l (i+4+57*(cycle n p:Int)) (by omega)
  rw [← location,stage] at e
  rw [Ruler.frame,Ruler.frame,run,
    show i+↑(39*cycle n p:Nat)=i+4+57*(cycle n p:Int)-4-18*(cycle n p:Int) by omega,e]
  rw [row,shift,base,if_pos (by omega)]
  exact congrArg (west n p) (by omega)

theorem singleBit (n : Nat) (p : List Op) (tail : Row) (i : Int) (l : i≠-1) :
    row n p true tail i=row n p false tail i := by
  rw [row,shift,row,shift,base,base]
  split
  · rfl
  split
  · have h : ∀ j : Fin 12, j.val≠3 →
        (source 0 true).testBit j.val=(source 0 false).testBit j.val := by decide +kernel
    exact h ⟨(i- -4).toNat,by omega⟩ (by change (i- -4).toNat≠3;omega)
  rfl

end Rule30.DrumPitch.Port
