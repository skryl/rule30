import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteTallyRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A uniform clock for signed unit changes. A low operand holds
the value for either sign. A high operand increments or decrements
as selected by the separate sign field. A decrement of zero is
observable three ticks before the nominal boundary.
-/

namespace Field.Write.Tally
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d sub : Bool}


def word (q : Nat) := decide (q%2=1)
def Holds (x : Tape) (n q : Nat) := Running x n (q/2) (word q)
def valid (sub d : Bool) (q : Nat) := sub=true → d=true → 0<q
def change (sub d : Bool) (q : Nat) := q+(!sub && d).toNat-(sub && d).toNat
def fault (sub d : Bool) (q : Nat) := sub && d && (q==0)
def earlyCount (sub d : Bool) (q : Nat) := q/2+(gain sub d (word q)-15)

variable {q : Nat}

theorem encode (i : Nat) (c : Bool) : (2*i+c.toNat)/2=i ∧ word (2*i+c.toNat)=c := by
  cases c <;> simp [word] <;> omega

theorem arithmetic (sub d : Bool) (q : Nat) :
    2*earlyCount sub d q+(word q ^^ d).toNat+(sub && d).toNat =
      2+q+(!sub && d).toNat := by
  have h := amount sub d (word q)
  have l := floor sub d (word q)
  have v : 2*(q/2)+(word q).toNat=q := by
    cases e : word q <;> simp [word] at e ⊢ <;> omega
  unfold earlyCount
  omega

theorem early (hn : 2≤n) (h : Holds x n q) (p : drop x n=block sub d s) :
    Running (steps x 216) (n+336) (earlyCount sub d q) (word q ^^ d) ∧
    drop (steps x 216) (n+336)=fillTrace (stack 18) s := by
  have r := arrive hn h p
  have l := floor sub d (word q)
  rw [show q/2+(3+gain sub d (word q))=18+earlyCount sub d q by unfold earlyCount;omega] at r
  have g : trace (steps x 216) (n+336) 216=stack 18 := r.pulses.split.1
  exact ⟨r.delay,by rw [Repeat.before,g,endStock p]⟩

theorem zero (sub d : Bool) (q : Nat) :
    (earlyCount sub d q==0)=fault sub d q := by
  apply Bool.eq_iff_iff.mpr
  unfold earlyCount gain fault
  cases e : word q <;> cases sub <;> cases d <;> simp [word] at e ⊢ <;> omega

theorem report (hn : 2≤n) (h : Holds x n q) (p : drop x n=block sub d s)
    (v : Stable s) (a : s 0=false) :
    steps x 225 (n+336)=fault sub d q := by
  obtain ⟨r,t⟩ := early hn h p
  rw [stack,cycle v] at t
  have e : steps x 216 (n+336)=false := (congrFun t 0).trans a
  rw [show 225=216+9 by decide,steps_add,zeroBit r e,zero]

theorem advance (hn : 2≤n) (h : Holds x n q) (p : drop x n=block sub d s)
    (l : valid sub d q) :
    Holds (steps x 228) (n+336) (change sub d q) ∧
    drop (steps x 228) (n+336)=fillTrace (stack 19) s := by
  have a := arithmetic sub d q
  have v : 2+change sub d q=2*earlyCount sub d q+(word q ^^ d).toNat := by
    unfold change
    cases sub <;> cases d <;> simp [valid] at l a ⊢ <;> omega
  have e := encode (earlyCount sub d q) (word q ^^ d)
  rw [←v] at e
  have b : word (change sub d q)=(word q ^^ d) := by
    rw [←e.2,word,word,show (2+change sub d q)%2=change sub d q%2 by omega]
  have r := arrive hn h p
  have f := floor sub d (word q)
  unfold earlyCount at e
  rw [show q/2+(3+gain sub d (word q))=19+change sub d q/2 by omega,←b] at r
  have g : trace (steps x 228) (n+336) 228=stack 19 := r.pulses.split.1
  exact ⟨r.delay,by rw [Repeat.before,g,endStock p]⟩

end Field.Write.Tally

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
