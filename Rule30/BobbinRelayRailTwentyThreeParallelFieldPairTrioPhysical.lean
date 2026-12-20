import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioStream

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A physical stream. Each instruction has exactly one editable
site on the initial row. No intervention is used to run the
program. Receivers expose the zero test and both register
bits on the same ordinary forward orbit.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Stream

def seed (c : Bool) (a : Input) := steps (board c a) 8
def install (c : Bool) (a : Input) := RingScan.row (seed c a)
def edit (a : Input) (j : Nat) (b : Bool) : Input := fun i => if i=j then b else a i
def site (c : Bool) (j : Nat) : Int := -↑(port c j+17:Nat)
def arrival (c : Bool) (a : Input) (j : Nat) := clock c j+12*count c a j

variable (c : Bool) (a : Input)

theorem literalPin (j : Nat) :
    drop (board c a) (port c j)=Write.load (!(a j)) (rest c (rules c a (j+1))) := by
  rw [literal,shape]

theorem raw (j : Nat) : install c a (site c j)=a j := by
  rw [install,site,RingScan.row,if_neg (by omega),Int.neg_neg,show (↑(port c j+17:Nat):Int).toNat=port c j+17 by omega]
  exact pin (literalPin c a j)

theorem same (j : Nat) (b : Bool) :
    ∀r<port c j,board c a r=board c (edit a j b) r := by
  intro r l
  rw [board,board,Machine.Fixed.supply,Machine.Fixed.supply,Rec.concat,Rec.concat]
  split
  · rfl
  rw [Machine.Fixed.preload,Machine.Fixed.preload,rules,rules,edit,if_neg (by
    unfold port at l
    cases c <;> unfold width at * <;> simp at * <;> omega)]

theorem later (j : Nat) (b : Bool) : rules c (edit a j b) (j+1)=rules c a (j+1) := by
  funext i
  rw [rules,rules,edit,if_neg (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self j)
    (Nat.le_add_right _ (i/width c))))]

theorem single (j : Nat) (b : Bool) :
    seed c (edit a j b)=RingScan.replace (seed c a) (port c j+17) b := by
  have h := literalPin c (edit a j b) j
  rw [later,show edit a j b j=b by simp [edit]] at h
  exact one (by unfold port;omega) (literalPin c a j) (same c a j b) h

theorem separated (j : Nat) (b : Bool) (z : Int) :
    install c (edit a j b) z=if z=site c j then b else install c a z := by
  rw [install,install,single,RingScan.row,RingScan.row,site]
  by_cases e : 0<z
  · rw [if_pos e,if_neg (by omega),if_pos e]
  rw [if_neg e,if_neg e,RingScan.replace]
  split <;> split <;> first | rfl | omega

theorem physical (r q : Nat) (l : 8≤r) :
    Rule30.run (install c a) (r-8) (↑(r-8:Nat)-↑q)=steps (board c a) r q := by
  have e := congrFun (run_eq (seed c a) (r-8)) q
  rw [seed,←steps_add,Nat.add_sub_of_le l] at e
  simpa only [install,seed,atTime,Cascade.frame,Int.zero_add] using e

theorem zeroTest (j : Nat) :
    Rule30.run (install c a) (clock c j+4)
      (↑(clock c j+4:Nat)-↑(port c j+4:Nat))=decide (count c a j=0) := by
  obtain ⟨g,t⟩ := flow c a j
  have e := sense (by unfold port;omega) g (t.trans (expose c a j))
  rw [zero,←steps_add,←physical c a _ _ (by omega),
    show clock c j+12-8=clock c j+4 by omega] at e
  exact e

def sample (j i : Nat) := Rule30.run (install c a) (arrival c a j+i-8)
  (↑(arrival c a j+i-8:Nat)-↑(port c j-1:Nat))

theorem result (j : Nat) (l : 0<j) :
    (sample c a j 6,sample c a j 2)=(decide (state c a j≠0),decide (state c a j=2)) := by
  have e : 8≤arrival c a j := by unfold arrival clock;cases c <;> unfold rate <;> simp <;> omega
  have h := read (by unfold port;omega) (flow c a j).1
  rw [←steps_add] at h
  rw [reading,←steps_add,←steps_add] at h
  rw [sample,sample,physical _ _ _ _ (by omega),physical _ _ _ _ (by omega)]
  exact h

end Stream

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
