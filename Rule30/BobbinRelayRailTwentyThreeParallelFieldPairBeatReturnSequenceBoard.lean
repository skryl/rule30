import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairBeatReturnSequence

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Literal finite starts for a complete sequence, with one independent input cell. The entire chain of output markers and contacts lies within the same blank-ended Rule 30 orbit.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Port
open Rule30.Grid.Revisit.Visit.Quad.Pulse

namespace Return
open Link

variable {x s : Tape} {n i j k : Nat} {a b c z : Bool}

namespace Sequence

def raw (w : List Action) (h : Bool) :=
  Machine.Fixed.supply 0 h (stock w (fun _ => false))

def extent (w : List Action) := 16+size w
def board (w : List Action) (h : Bool) := Rec.concat (raw w h) (extent w) (fun _ => false)

theorem blank (w : List Action) (h : Bool) :
    drop (board w h) (extent w)=(fun _ => false) := Rec.tail _ _ _

theorem pin (w : List Action) (h : Bool) (r : Nat) :
    board w h r=if r=9 then h else board w false r := by
  have e : ∀b : Bool, ∀j : Fin 16,
      (Field.head b).testBit j.val=if j.val=9 then b else (Field.head false).testBit j.val := by
    decide +kernel
  by_cases l : r<16
  · rw [board,board,Rec.concat,Rec.concat,if_pos (by unfold extent;omega : r<extent w),if_pos (by unfold extent;omega : r<extent w),raw,raw,Machine.Fixed.supply,Machine.Fixed.supply,
      Rec.concat,Rec.concat,if_pos l,if_pos l]
    exact e h ⟨r,l⟩
  simp only [board,raw,Rec.concat,Machine.Fixed.supply,if_neg l,if_neg (by omega : r≠9)]

theorem joined (u v : List Action) : size (u++v)=size u+size v := by
  induction u with
  | nil => simp [size]
  | cons a u ih => rw [List.cons_append,size,size,ih,Nat.add_assoc]

theorem atCut (u v : List Action) (h : Bool) :
    let y := steps (raw (u++v) h) (ticks u)
    Running y (extent u) 0 (output u h) ∧ drop y (extent u)=stock v (fun _ => false) := by
  rw [raw,append]
  obtain ⟨f,d⟩ := Machine.Fixed.start 0 h (stock u (stock v (fun _ => false)))
  exact run u (by decide) f d

theorem limit {x y : Tape} {k : Nat} (g : ∀j<k,x j=y j) (t : Nat) :
    ∀j<k,steps x t j=steps y t j := by
  induction t with
  | zero => exact g
  | succ t ih =>
    intro j l
    match j with
    | 0 => exact ih _ l
    | 1 => rw [steps,steps,push,push,ih _ l,ih 0 (by omega)]
    | j+2 => rw [steps,steps,push,push,ih _ l,ih (j+1) (by omega),ih j (by omega)]

theorem crop (w : List Action) (h : Bool) (t : Nat) :
    ∀j<extent w,steps (board w h) t j=steps (raw w h) t j :=
  limit (fun _ l => if_pos l) t

theorem physical (u v : List Action) (h : Bool) :
    let t := ticks u+6
    Rule30.run (row (board (u++v) h)) t (↑t-↑(extent u-1))=output u h := by
  have p : atTime (board (u++v) h) (ticks u+6) (extent u-1)=output u h := by
    rw [run_eq,crop _ _ _ _ (by unfold extent;rw [joined];omega),steps_add]
    exact marker (by unfold extent;omega) (atCut u v h).1
  simpa only [atTime,Cascade.frame,Int.zero_add] using p

theorem contact (u v : List Action) (a : Action) (h : Bool) :
    let y := row (board (u++a::v) h)
    let t := ticks u+(96*a.date+18)
    let r : Int := ↑t-↑(a.cut (extent u)+20)
    Rule30.run y (ticks u+450) (↑(ticks u+450:Nat)-↑(extent u+659:Nat))=a.bit (output u h) ∧
    Rule30.run y t r=(!(a.bit (output u h))) ∧ Rule30.run y (t+3) r=a.next (output u h) := by
  obtain ⟨f,d⟩ := atCut u (a::v) h
  rw [stock] at d
  have low : 2≤extent u := by unfold extent;omega
  have b : extent (u++a::v)=a.cut (extent u)+290+size v := by
    unfold extent Action.cut
    rw [joined,size,Action.rays]
    omega
  have e : 660≤width (route a.m a.u a.v) := by
    have q := a.shape.1
    unfold Action.rays at q
    omega
  obtain ⟨t,z,_⟩ := a.step low f d
  have q := source a low f d
  rw [←steps_add,←crop _ _ _ _ (by rw [b];unfold Action.cut;omega),←run_eq] at q
  rw [←steps_add,←crop _ _ _ _ (by rw [b];omega),←run_eq] at t z
  simp only [atTime,Cascade.frame,Int.zero_add] at q t z
  rw [show ticks u+(96*a.date+21)=ticks u+(96*a.date+18)+3 by omega,
    show (↑(ticks u+(96*a.date+18)+3:Nat)-↑(a.cut (extent u)+23:Nat):Int)=
      ↑(ticks u+(96*a.date+18):Nat)-↑(a.cut (extent u)+20:Nat) by omega] at z
  exact ⟨q,t,z⟩

end Sequence

end Return

end Port

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
