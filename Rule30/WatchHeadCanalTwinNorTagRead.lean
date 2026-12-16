import Rule30.WatchHeadCanalTwinNorTag

/-! Eight fixed observations of single rows extract the complete tapes.
All subsequent reads reuse the three local Link views. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Tag
open Rule30.CyclicScan.Twin (Bits)
open Meter.Thirteen
open Compass.Pulse (Word)
set_option Elab.async false

def input (z : Bits) : Two.Data := (!z.1,!z.2)
def slot (b v : Bool) : Word := if b then [v] else []

def boot (x : Nat → Bool) : Nat → Word
  | 0 => [!x 33,!x 29,x 2]
  | 1 => [x 28,x 1] ++ slot (x 32) (x 3)
  | 2 => [x 4] ++ slot (x 30) (x 1) ++ slot (x 29) (x 4)
  | 3 => slot (x 25) (x 29) ++ [x 27,x 29] ++ slot (!x 29) (x 3)
  | 4 => slot (x 25) (x 4) ++ slot (x 29) (x 1) ++ slot (x 29) (x 4) ++
      slot (x 30) (!x 29)
  | 5 => [x 25] ++ slot (x 23) (x 2) ++ slot (x 28) (x 23)
  | 6 => [x 22] ++ slot (x 26) (x 3) ++ [x 1]
  | _ => slot (x 25) (x 24) ++ [x 21]

def startAt : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 7
  | 3 => 8
  | 4 => 10
  | 5 => 16
  | 6 => 19
  | _ => 21

def time (k : Nat) := if k<8 then startAt k else 65+Cycle.time k
def width : Nat → Nat
  | 0 => 33
  | 1 => 32
  | 2 => 30
  | 3 => 29
  | 4 => 30
  | 5 => 28
  | 6 => 26
  | _ => 25

def crop (x : Nat → Bool) (k j : Nat) := if 0<j ∧ j≤width k then x j else false

def display (x : Row) (k : Nat) : Word :=
  if k<8 then boot (crop (fun j => x ↑j) k) k
  else match (k-8)%3 with
    | 0 => Link.read x
    | 1 => Cycle.zero x
    | _ => Cycle.one x

def readAt (y : Nat → Row) (k : Nat) := display (y (time k)) k

theorem increasing (k : Nat) : time k<time (k+1) := by
  by_cases h : k<8
  · have a : ∀i : Fin 8,time i.val<time (i.val+1) := by decide +kernel
    exact a ⟨k,h⟩
  rw [time,if_neg h,time,if_neg (by omega)]
  exact Nat.add_lt_add_left (Cycle.increasing k) _

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem samples : ∀a b : Bool,∀k : Fin 8,
    let z := (a,b)
    let d := stage z (startAt k.val)
    startAt k.val≤horizon z ∧ width k.val≤d.width ∧
      ∀v∈d.free, boot (crop (fun j => (d.val v).testBit (j-1)) k.val) k.val =
        (Cycle.current (input z) k.val).tape := by decide +kernel

theorem early {x : Row} {z : Bits} {k : Nat} (h : Ready x 0 z) (e : k<8) :
    readAt (run x) k=(Cycle.current (input z) k).tape := by
  obtain ⟨l,w,p⟩ := samples z.1 z.2 ⟨k,e⟩
  dsimp only at l w p
  change width k≤(stage z (startAt k)).width at w
  obtain ⟨_,v,hv,u⟩ := frame h l
  rw [readAt,time,if_pos e,display,if_pos e,←p v hv]
  refine congrArg (fun f => boot f k) ?_
  funext j
  dsimp only [crop]
  split
  · have g := u (j-1) (by omega)
    rw [show (0:Int)+1+↑(j-1:Nat)=↑j by omega] at g
    exact g.symm
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Tag
