import Rule30.CopperDartResult

/-! Load an arbitrary finite word at consecutive ranks of a single ordinary Rule 30 row. The successive spacings adapt to its actual bits. -/
namespace Rule30.Copper.Atlas
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)

open Dart (Ray distance lane)

theorem shiftFlip {x : Row} {t : Nat} {r : Int} (h : Rightmost (frame x t) x r)
    (d : Int) : Rightmost (frame (Copper.place x d) t) (Copper.place x d) (r-d) := by
  constructor
  · rw [frame,Copper.translate,Copper.place,←Int.add_assoc,show d+(r-d)=r by omega]
    exact h.1
  intro i l
  rw [frame,Copper.translate,Copper.place,←Int.add_assoc]
  exact h.2 _ (by omega)

def extend (c : Ray) (b : Bool) : Ray where
  x := Copper.place (lane c b) (0-↑(distance c b))
  period := c.period+c.period
  flip := by
    have f := shiftFlip (Dart.nextRay c b).2.2 (0-↑(distance c b))
    rwa [Int.sub_self] at f

def bank : Ray → Word → Ray
  | c, [] => c
  | c, b::v => bank (extend c b) v

def depth : Ray → Word → Nat
  | _, [] => 0
  | c, b::v => distance c b + depth (extend c b) v

theorem rate (c : Ray) (w : Word) : (bank c w).period=c.period*2^w.length := by
  induction w generalizing c with
  | nil => simp [bank]
  | cons b w ih =>
    rw [bank,ih,List.length_cons,Nat.pow_succ',←Nat.mul_assoc,Nat.mul_two]
    rfl

theorem compose (c : Ray) (w v : Word) : bank c (w++v)=bank (bank c w) v := by
  induction w generalizing c with
  | nil => rfl
  | cons b w ih => exact ih (extend c b)

theorem distanceSum (c : Ray) (w v : Word) :
    depth c (w++v)=depth c w+depth (bank c w) v := by
  induction w generalizing c with
  | nil => simp [depth,bank]
  | cons b w ih =>
    rw [List.cons_append,depth,depth,bank,ih,Nat.add_assoc]

theorem prior (c : Ray) (w : Word) (i : Int) (h : ↑(depth c w)<i) :
    (bank c w).x i=c.x (i-↑(depth c w)) := by
  induction w generalizing c with
  | nil => simp [bank,depth]
  | cons b w ih =>
    rw [depth] at h
    rw [bank,ih _ (by omega),depth]
    change lane c b (0-↑(distance c b)+(i-↑(depth (extend c b) w)))=_
    simp only [lane]
    rw [if_pos (by omega)]
    congr 1;omega

theorem digit (c : Ray) (b : Bool) (v : Word) :
    (bank c (b::v)).x ↑(depth c (b::v))=b := by
  have p := (Dart.range c b).1
  rw [bank,depth,prior _ _ _ (by omega),extend]
  simp only [Copper.place,lane]
  rw [if_neg (by omega),if_pos (by omega)]

theorem rank (c : Ray) (w v : Word) (b : Bool) :
    let y := (bank c (w++b::v)).x
    let r := depth (bank c w) (b::v)
    0<r ∧ y ↑r=b ∧ Rightmost (frame y (c.period*2^w.length)) y ↑r := by
  rw [compose,←rate]
  let d := bank c w
  refine ⟨?_,digit d b v,?_⟩
  · have p := (Dart.range d b).1
    change 0<distance d b + depth (extend d b) v
    omega
  let r := depth d (b::v)
  have f := shiftFlip d.flip (0-↑r)
  rw [show (0:Int)-(0-↑r)=↑r by omega] at f
  apply GuardMeet.transfer f
  intro i l
  rw [prior d _ i l,Copper.place]
  congr 1;omega

def advanceBank (c : Ray) (t : Nat) : Ray where
  x := frame c.x t
  period := c.period
  flip := by
    have f := Ruler.front c.flip t
    rwa [←Ruler.add,Nat.add_comm,Ruler.add] at f

end Rule30.Copper.Atlas
