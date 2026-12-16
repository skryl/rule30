import Rule30.TrackChimeRallyLive

namespace Rule30.TrackChime.Rally
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)

/-! Each full plate of 548 cells is an independent contact.
A primary raises one site and increases the first output length by
three. A retry also lowers a second site, leaving that length fixed. -/

inductive Slot where | off | call | retry
deriving DecidableEq,Repr

def lead : Word := [true,false,false,false,false,false,false,true]

def armed : Slot → Bool
  | .off => false
  | _ => true

def primary : Slot → Nat
  | .call => 1
  | _ => 0

def signal : List Slot → Bool
  | [] => false
  | k::s => armed k || signal s

def countCalls : List Slot → Nat
  | [] => 0
  | k::s => primary k+countCalls s

def clean : List Slot → List Slot
  | [] => []
  | _::s => .off :: clean s

def tile (k : Slot) : Word := List.ofFn fun i : Fin 548 =>
  if i.val=78 then armed k
  else if i.val=438 then decide (k≠.retry)
  else Steer.base (23+↑i.val)

def cap : Word := List.ofFn fun i : Fin 560 =>
  if i.val<525 then Steer.base (23+↑i.val)
  else (Steer.body true).testBit (i.val-525)

def strip : List Slot → Word
  | [] => cap
  | k::s => tile k ++ strip s

def mass (w : Word) := (encode (sel w)).length

theorem tile_size (k : Slot) : (tile k).length=548 := List.length_ofFn

def marks (k : Slot) : Word := List.ofFn fun i : Fin 137 =>
  if i.val=19 then armed k
  else if i.val=109 then decide (k≠.retry)
  else Steer.base (25+4*↑i.val)

theorem picked (k : Slot) : sel (tile k)=marks k := by
  apply List.ext_getElem?
  intro i
  rw [sel,pick_at_of_pos (by decide),tile,marks,List.getElem?_ofFn,List.getElem?_ofFn]
  by_cases h : i<137
  · rw [dif_pos (by omega),dif_pos h]
    dsimp only
    simp only [show 4*i+2=78 ↔ i=19 by omega,show 4*i+2=438 ↔ i=109 by omega,
      show (23:Int)+↑(4*i+2:Nat)=25+4*↑i by omega]
  rw [dif_neg (by omega),dif_neg h]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem weights (k : Slot) : mass (tile k)=350+3*primary k := by
  rw [mass,picked]
  cases k <;> decide +kernel

theorem mass_append (x y : Word) (l : x.length%4=0) :
    mass (x++y)=mass x+mass y := by
  rw [mass,sel_append _ _ l,split,List.length_append];rfl

variable (s : List Slot)

theorem length : (strip s).length=548*s.length+560 := by
  induction s with
  | nil => rfl
  | cons k s ih => rw [strip,List.length_append,tile_size,ih,List.length_cons];omega

theorem aligned_strip : (strip s).length%4=0 := by rw [length];omega

theorem clean_length : (clean s).length=s.length := by
  induction s with
  | nil => rfl
  | cons k s ih => rw [clean,List.length_cons,List.length_cons,ih]

theorem raised : mass (strip s)=mass (strip (clean s))+3*countCalls s := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    rw [strip,clean,strip,mass_append _ _ (by rw [tile_size]),
      mass_append (tile .off) _ (by rw [tile_size]),weights,weights,
      countCalls,show primary .off=0 from rfl]
    omega

theorem absent (e : signal s=false) : clean s=s := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    cases k with
    | off => rw [clean,ih (by simpa [signal,armed] using e)]
    | call | retry => contradiction

def legal := countCalls s=(signal s).toNat
def base := sel (strip (clean s))
def fits (m : Nat) := Room (base s) m
def input (m : Nat) := strip s ++ spread (route (base s) m)

theorem good (m : Nat) : fits s m ↔ 8*(137*s.length+145)≤S m := by
  rw [fits,Room,base,sel,pick_length,length,clean_length]
  omega

theorem possible : fits s (8*(137*s.length+145)) := by
  rw [good]
  have := Nat.lt_two_pow_self (n:=2*(8*(137*s.length+145)))
  unfold S;omega

theorem size_input (m : Nat) :
    (input s m).length=4*((base s ++ route (base s) m).length)+1 := by
  rw [input,List.length_append,spread_size,length,List.length_append]
  unfold base sel
  rw [pick_length,length,clean_length]
  omega

theorem launch (m : Nat) :
    (Latch.machine U).state (false,input s m) 2=
      (false,output (sel (strip s)++route (base s) m)) := by
  rw [selected _ (by rw [size_input];omega),input,sel_append _ _ (aligned_strip s),spread_sel]

theorem activated (m : Nat) (h : fits s m) :
    (output (sel (strip s)++route (base s) m)).length =
      8*S m-3+3*countCalls s := by
  rw [←width _ _ h,carry,carry,List.length_append,List.length_append,
    output,output,List.length_cons,List.length_cons]
  have e := raised s
  unfold mass at e
  unfold base;omega

end Rule30.TrackChime.Rally
