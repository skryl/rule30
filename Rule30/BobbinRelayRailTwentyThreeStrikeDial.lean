import Rule30.BobbinRelayRailTwentyThreeStrikeTurn

/-! A finite eastern patch makes a chosen raw input flip for the first time on an arbitrary prescribed 92-tick visit. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Dial

def width (n : Nat) := 92*n
def east (n : Nat) (y : Row) (j : Int) := if j ≤ ↑(2*width n) then y j else false

/-- The three adjacent sites are free. Every other site depends only on the timer. -/
def row (n : Nat) (y : Row) (s a b : Bool) : Row := fun z =>
  let j := z - pin 0
  if 0 < j then east n y j else
  if j=0 then s else if j= -1 then a else if j= -2 then b else false

def atPin (x : Row) (t : Nat) := sample x 0 t 0

theorem initial (n : Nat) (y : Row) (s a b : Bool) :
    atPin (row n y s a b) 0=s ∧
    sample (row n y s a b) 0 0 (-1)=a ∧
    sample (row n y s a b) 0 0 (-2)=b := by
  exact ⟨rfl,rfl,rfl⟩

theorem finite {z : Int} (n : Nat) (y : Row) (s a b : Bool)
    (l : z < pin 0-2 ∨ pin 0 + ↑(2*width n) < z) :
    row n y s a b z=false := by
  unfold row east
  dsimp only
  split
  · rw [if_neg (by omega)]
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]

def crop (x : Row) (t : Nat) := sample x 0 t

variable {n t u : Nat} {x y : Row}

theorem cone (x : Row) (t n : Nat) (s a b : Bool) (u : Nat) (j : Int)
    (p : 0 < j) (l : j+2*↑u ≤ ↑(2*width n)) :
    sample (row n (crop x t) s a b) 0 u j = sample x 0 (t+u) j := by
  induction u generalizing j with
  | zero =>
    change row n (crop x t) s a b (pin 0+j+↑(0:Nat))=_
    rw [row]
    rw [show pin 0 + j + ↑(0:Nat)-pin 0=j by omega]
    rw [if_pos p,east,if_pos (by omega)]
    rfl
  | succ u ih =>
    rw [tick,←Nat.add_assoc,tick x,ih j p (by omega),
      ih (j+1) (by omega) (by omega), ih (j+2) (by omega) (by omega)]

theorem line (x : Row) (t n : Nat) (s a b : Bool) (u : Nat) (l : u≤width n) :
    atPin (row n (crop x t) s a b) u =
      (s ^^ (atPin x t ^^ atPin x (t+u))) := by
  induction u with
  | zero => rw [(initial _ _ _ _ _).1,Nat.add_zero];simp
  | succ u ih =>
    have h := ih (by omega)
    unfold atPin at *
    rw [tick,←Nat.add_assoc,tick x,h,
      cone x t n s a b u (0+1) (by decide) (by omega),
      cone x t n s a b u (0+2) (by decide) (by omega)]
    simp only [Bool.xor_assoc]

end Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
