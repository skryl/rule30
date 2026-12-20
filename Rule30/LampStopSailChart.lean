import Rule30.LampStopSailReturn

/-!
Each X pair (or its Y script) has distinct positions in a returned
packet. The leading optional pair is driven by five raw sites in
the moving trit. Site 4 stores the cursor with inverted polarity.
The X layout makes no address decisions based on live values.
-/
namespace Rule30.LampStop.Sail
open Packet TritLatch TrackSpool DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500

def pins (p y : Bool) : List (Fin 322) :=
  if !y then [71,2,3,4,6,10,12,14,15,73,16,22,23,24,26,30]
  else if p then [2,3,71,4,6,10,12,14,15,16,22,23,24,26,73,30,32,34,35,36,42,43,44,77,46,50,52,54,55,56,78,62,63,64,66,72,76,86,91,80,92,98,100,104,110,118,120,130]
  else [2,3,71,4,6,10,12,14,15,16,22,23,24,26,30,73,32,34,35,36,42,43,44,46]

def headPin (i : Fin 322) : Option (Fin 12) :=
  match i.val with
  | 71 => some 7 | 73 => some 8 | 77 => some 9 | 78 => some 10 | 80 => some 11 | _ => none

def addresses (p y : Bool) :=
  (pins p y).map fun i => match headPin i with
    | some j => j.val
    | none => 12+i.val

def read (f : Fin 322 → Bool) (p y : Bool) := Window.trim ((pins p y).map f)
def lead (g : Fin 12 → Bool) (f : Fin 322 → Bool) (p y : Bool) :=
  read (fun i => match headPin i with | some j => g j | none => f i) p y

def data (b : Bool) (i : Fin 322) := (evolve (trit.command (Shuttle.command b)) 2).testBit i.val
def live (p : Bool) (i : Fin 12) := (evolve (trit.state (stateBit p)) 2).testBit i.val
def item (p y b : Bool) := if b then Lanes.text p y pair else []

theorem distinct (p y : Bool) : (pins p y).Nodup ∧ (addresses p y).Nodup ∧
    4∉addresses p y := by cases p <;> cases y <;> decide +kernel

theorem chart (p y b : Bool) : read (data b) p y=item p y b := by
  cases p <;> cases y <;> cases b <;> decide +kernel

theorem frontChart (p y : Bool) : lead (live p) (data true) p y=item p y p ∧
    (!live p 4)=p := by
  cases p <;> cases y <;> decide +kernel

def part (x : Row) (m l j k : Nat) (i : Fin 322) := x (atSlot m l k j+2+↑i.val)
def bank (x : Row) (l n j : Nat) (i : Fin 12) := x (post l n j+2+↑i.val)

theorem returned (n j : Nat) (bs : Word) (k : Nat) (b : Bool)
    (h : (Shuttle.stream bs)[k]?=some b) :
    part (run ((code n).row bs) (atTime bs.length j)) (width bs.length n) bs.length j k=data b := by
  funext i
  have t := (slot n j bs k b h).after 2 (m:=322) (by decide) i.val i.isLt
  rw [atTime,run_add,part]
  exact t.symm

theorem fresh {j n : Nat} (a : j≤n) (bs : Word) :
    bank (run ((code n).row bs) (atTime bs.length j)) bs.length n j=live (Shuttle.parity bs) := by
  funext i
  have t := (register a bs).after 2 (m:=12) (by decide) i.val i.isLt
  rw [atTime,run_add,bank]
  exact t.symm

theorem literal (n j : Nat) (bs : Word) (k : Nat) (b p y : Bool)
    (h : (Shuttle.stream bs)[k]?=some b) :
    read (part (run ((code n).row bs) (atTime bs.length j)) (width bs.length n) bs.length j k)
      p y=item p y b := by rw [returned n j bs k b h,chart]

end Rule30.LampStop.Sail
