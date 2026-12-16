import Rule30.WatchHeadCanalMeterThirteenSplit

/-! Two generated bits can drive both timing and veto on one clock.
The program (0, 1, 01) runs on A1(!B)0. The first field is A.
The second field is the active-high occupancy !B. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate
open Packet
open Meter.Thirteen
open Two (Data)
open Compass.Pulse (Word)

def code (p : Data) := 0xc89107+33554432*p.1.toNat+2097152*(!p.2).toNat
def Start (x : Row) (p : Data) := Lower x 0 4 ∧ Has x 1 26 (code p)
def contact (a : Bool) := 46+13*a.toNat
def date (a : Bool) := contact a+8
def limit (p : Data) := if p.2 then date p.1 else 41

def time (k : Nat) :=
  if k<8 then [0,1,7,8,12,14,21,31][k]!
  else 33+Cycle.time k

def slot (b a : Bool) : Word := if b then [a] else []

def head (x : Row) : Word :=
  if x (-3) then [] else slot (!x 6) (x 1) ++ [x 3] ++ slot (x 5) (x 5)
def middle (x : Row) : Word := slot (!x 1) (x 4) ++ [x 2]
def last (x : Row) : Word := [x (-2)] ++ slot (x (-2) && x 3) (x 2)

def boot (x : Row) (k : Nat) : Word := match k with
  | 0 => [x 26,x 24,!x 22,x 21]
  | 1 => [x 22,x 21,x 24] ++ slot (!x 25) (x 18)
  | 2 => [x 20,x 17] ++ slot (!x 23) (x 16) ++ [x 18]
  | 3 => [x 21] ++ slot (!x 22) (x 19) ++ [x 18] ++ (if !x 20 then [x 16,x 17] else [])
  | 4 => slot (x 20) (x 16) ++ [x 13] ++ (if !x 18 then [x 15,x 14] else [])
  | 5 => (if x 16 then [!x 20,x 20] else []) ++ [x 15]
  | 6 => (if x 13 then [x 12,x 11] else []) ++ [!x 17,x 10]
  | 7 => [x 6] ++ slot (!x 10) (x 7) ++ slot (x 9) (x 9)
  | _ => []

def view (x : Row) (k : Nat) :=
  if k<8 then boot x k else match (k-8)%3 with
    | 0 => head x
    | 1 => middle x
    | _ => last x

def Aligned (y : Nat → Row) (p : Data) :=
  ∀k, Split.Covers p k → view (y (time k)) k=(Split.current p k).tape

theorem ordered (k : Nat) : time k<time (k+1) := by
  by_cases h : k<8
  · have g : ∀i : Fin 8,time i.val<time (i.val+1) := by decide +kernel
    exact g ⟨k,h⟩
  simp only [time, if_neg h, if_neg (show ¬k+1<8 by omega)]
  exact Nat.add_lt_add_left (Cycle.increasing k) _

theorem atEmpty (a : Bool) : time (Split.stop a)=date a := by cases a <;> rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate
