import Rule30.BobbinLogicTailBoundaryPulseRaw
import Rule30.ForwardLoomBobbinAlarm

/-! A seven-tick conversion from an ordinary operand register to a
stationary Holly Nine controller. The two header settings exchange
the live Y and draining Z encodings. Both preserve the entire same
western continuation. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace Field.Pair.BoundaryPulse.Home
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open HiddenTile

variable {x : Tape} {n : Nat} {b p : Bool} {y : Row}

def word (p : Bool) : Nat := if p then 0xc4 else 0x300
def prior (p : Bool) := (digits (if p then "0202020" else "2121200")).reverse
def west (y : Row) : Tape := fun i => y (-1-(i:Int))
def load (p : Bool) (y : Row) :=
  Rec.concat (word p).testBit 10 (Repeat.unscan (prior p) (west y))

def phase (p b : Bool) : Holly.Phase := if p ^^ b then 0 else 3
def mode (p b : Bool) : Bobbin.Mode := if p ^^ b then .z else .y
def drive (b : Bool) := ((register b).take 7).reverse
def center (x : Tape) (n : Nat) := Fir.view (RingScan.row x) (-(n:Int))

theorem header (hn : 2≤n) (h : Mark x n (register b)) (d : drop x n=load p y) :
    drop (steps x 7) (n+10)=west y := by
  obtain ⟨w,r⟩ := Stage.unpack d
  have u : examine 8 (word p) [] (register b) (prior p).reverse=true := by
    cases p <;> cases b <;> decide +kernel
  rw [past_irrelevant (by cases b <;> decide : 4≤(register b).length) _ _ _ (trace x n 4)] at u
  have g := examine_ok (l:=8) hn w rfl h.future u
  have e : trace (steps x 7) (n+10) 7=prior p := by
    rw [Future,List.length_reverse,List.reverse_reverse] at g
    rw [show (prior p).length=7 by cases p <;> rfl] at g
    exact g
  rw [Repeat.before,e,r,Repeat.packed]

theorem check (p b : Bool) (j : Fin 10) (l : j.val<Holly.width (phase p b)) :
    (Holly.data (phase p b)).testBit j.val=
      (Repeat.manyBits (drive b) (word p)).testBit (9-j.val) := by
  decide +revert +kernel

theorem deliver (hn : 2≤n) (h : Mark x n (register b)) (d : drop x n=load p y) :
    Holly.Held (center (steps x 7) (n+9)) y (phase p b) := by
  have e := header hn h d
  constructor
  · intro i l
    have a := congrFun e ((-1-i).toNat)
    rw [drop,west,show -1-↑(-1-i).toNat=i by omega] at a
    rw [center,Fir.view,RingScan.row,if_neg (by omega),
      show (-( -↑(n+9:Nat)+i)).toNat=n+10+(-1-i).toNat by omega]
    exact a
  intro j l
  have k : Holly.width (phase p b)≤10 := by cases p <;> cases b <;> decide
  have g := (Live.split (x:=x) (n:=n) (u:=drive b) (a:=(register b).drop 7)
    (by unfold drive;rw [List.reverse_reverse,List.take_append_drop];exact h.future)).1
  rw [At,show (drive b).length=7 by cases b <;> rfl] at g
  obtain ⟨w,_⟩ := Stage.unpack d
  have q := fillLocalMany (x:=drop x n) (y:=(word p).testBit) w (drive b) (9-j) (by omega)
  rw [center,Fir.view,RingScan.row,if_neg (by omega),
    show (-(-↑(n+9:Nat)+(0+↑j)):Int).toNat=n+(9-j) by omega]
  change _=drop (steps x 7) n (9-j)
  rw [Repeat.before,g,q,Repeat.many_ok]
  exact check p b ⟨j,by omega⟩ l

def stock (d : Nat) (p : Bool) := load p (Holly.Home.Nine.supply (Bobbin.feed d) 0)

theorem enter (d : Nat) (hn : 2≤n) (h : Mark x n (register b)) (g : drop x n=stock d p) :
    Bobbin.Ready (center (steps x 7) (n+9)) d (mode p b) := by
  have z : Bobbin.code (mode p b)=phase p b := by cases p <;> cases b <;> rfl
  rw [Bobbin.Ready,z]
  exact deliver hn h g

end Field.Pair.BoundaryPulse.Home

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
