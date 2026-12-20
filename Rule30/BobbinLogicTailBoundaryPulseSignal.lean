import Rule30.BobbinLogicTailBoundaryPulseSentry

/-! A complete finite NAND program with a continuously watched output.
The instructions execute successively on the orbit, generating the
next command. The alarm's continuation takes just the length. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace Field.Pair.BoundaryPulse.Nand.Signal
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open HiddenTile
open Register (detector)
open Restart (Past)

variable {x s : Tape} {n : Nat} {a b : Bool}

def instructions : List Bool → Tape → Tape
  | [],s => s
  | b::v,s => cap (BoundaryPulse.load b (Select.load (instructions v s)))

theorem next (hn : 2≤n) (h : Mark x n (register a))
    (d : drop x n=cap (BoundaryPulse.load b (Select.load s))) :
    steps x 42 (n+60)=a ∧ steps x 461 (n+697)=(!b) ∧
    Mark (steps x 1063) (n+1599) (register (result a b)) ∧
    drop (steps x 1063) (n+1599)=s := by
  have w := write hn h d
  obtain ⟨_,u,v⟩ := read (by omega) w
  obtain ⟨q,g,t⟩ := retain (a:=a) (by omega) u v
  obtain ⟨r,z⟩ := Select.run (j:=index a b) (by omega) g t
  rw [show (!Select.value (index a b))=result a b by cases a <;> cases b <;> rfl] at r
  simp only [←steps_add] at q r z
  exact ⟨w.bit,q,r,z⟩

theorem execute (v : List Bool) (hn : 2≤n) (h : Mark x n (register a))
    (d : drop x n=instructions v s) :
    Mark (steps x (1063*v.length)) (n+1599*v.length) (register (evaluate a v)) ∧
    drop (steps x (1063*v.length)) (n+1599*v.length)=s := by
  induction v generalizing x n a with
  | nil => exact ⟨h,d⟩
  | cons b v ih =>
    rw [instructions] at d
    obtain ⟨_,_,y,z⟩ := next hn h d
    have e := ih (by omega) y z
    rw [←steps_add,Nat.add_assoc] at e
    rw [List.length_cons,show 1063*(v.length+1)=1063+1063*v.length by omega,
      show 1599*(v.length+1)=1599+1599*v.length by omega]
    exact e

def input (a : Bool) (w : List Bool) :=
  Machine.Fixed.supply 0 a (instructions w (Sentry.load false (1063*w.length)))
def board (a : Bool) (w : List Bool) :=
  Sentry.board (input a w) (1063*w.length) (16+1599*w.length)
def atSite (k : Nat) := -Sentry.shift (1063*k+42) (16+1599*k+60)
def time (k : Nat) := Sentry.date (1063*k+42)

theorem pin (a : Bool) (w : List Bool) (i : Int) :
    board a w i=if i=atSite w.length-9 then a else board false w i := by
  have e : ∀a : Bool,∀j : Fin 16,(Field.head a).testBit j.val=
      if j.val=9 then a else (Field.head false).testBit j.val := by decide +kernel
  rw [board,board,Sentry.board,Sentry.board,Sentry.put,Sentry.put,Fir.view,Fir.view,
    RingScan.row,RingScan.row,atSite]
  split
  · rw [if_neg (by omega)]
  unfold input Machine.Fixed.supply
  let j := (-(Sentry.shift (1063*w.length+42) (16+1599*w.length+60)+i)).toNat
  simp only [show i= -Sentry.shift (1063*w.length+42) (16+1599*w.length+60)-9 ↔ j=9 by
    unfold j;omega]
  by_cases l : j<16
  · rw [Rec.concat,Rec.concat,if_pos l,if_pos l]
    exact e a ⟨j,l⟩
  rw [Rec.concat,Rec.concat,if_neg l,if_neg l,if_neg (by omega)]

theorem effect (a : Bool) (w : List Bool) :
    Rule30.run (board a w) (1063*w.length+42) (Sentry.port (1063*w.length+42))=
      evaluate a w ∧
    Past (board a w) (Sentry.bound (1063*w.length+42)) ∧
    (∀i,i>atSite w.length → board a w i=false) ∧
    ∀t,detector.fires (Rule30.run (board a w) t) ↔
      t=time w.length ∧ evaluate a w=true := by
  obtain ⟨f,d⟩ := Machine.Fixed.start 0 a
    (instructions w (Sentry.load false (1063*w.length)))
  obtain ⟨z,p⟩ := execute w (by decide) f.mark d
  obtain ⟨q,m,l,v⟩ := Sentry.report (by omega) z p
  exact ⟨q,m,l,fun t => by simpa only [Bool.xor_false] using v t⟩

theorem eventually (a : Bool) (w : List Bool) :
    detector.eventually (board a w) ↔ evaluate a w=true := by
  constructor
  · rintro ⟨t,u⟩
    exact (((effect a w).2.2.2 t).mp u).2
  intro z
  exact ⟨_,((effect a w).2.2.2 _).mpr ⟨rfl,z⟩⟩

end Field.Pair.BoundaryPulse.Nand.Signal

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
