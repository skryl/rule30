import Rule30.BobbinRelayRailTwentyThreeParallelFieldRegister

/-!
Classify exact returns of one or two twelve-tick clock pulses by
following the inverse carries across one spatial cell at a time.
The input to a scan is the final row, which at a return coincides
with its own starting row.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Return
open RingScan Carry
open Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open Ripple (history)
set_option maxHeartbeats 30000000
set_option maxRecDepth 18000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y : Tape} {u v : Trace} {l j i k : Nat} {b : Bool}

def result : Trace → Bool → Bool
  | [],b => b
  | q::t,b => result t (q.next b).bit

theorem zero (u : Trace) (x : Tape) :
    Repeat.unscan u x 0=result u (x 0) := by
  induction u generalizing x with
  | nil => rfl
  | cons q t ih =>
    rw [Repeat.unscan,ih,result]
    rfl

theorem output (u : Trace) (x : Tape) (j : Nat) :
    Repeat.unscan u x j=result (walk u x j) (x j) := by
  have z := congrFun (Race.Guard.Stable.after u x j) 0
  rw [zero,drop,drop,Nat.add_zero] at z
  exact z

def doubled (u : Trace) := u++u
def twice := doubled history

def Rest (u : Trace) (x : Tape) (l : Nat) :=
  ∀j<l,Repeat.unscan u x j=x j

theorem launch (h : Rest u x l) (v : j<l) :
    result (walk u x j) (x j)=x j := by
  rw [←output,h _ v]

theorem rest {w : Nat} (h : Steady u v w l) : Rest u w.testBit l := by
  intro j m
  have z : ∀n≤j,Repeat.unscan u (fillTrace u w.testBit) n=Repeat.unscan u w.testBit n := by
    intro n a
    rw [output,output,cover (y:=w.testBit) (n:=n) (fun k d => h.2 ⟨k,by omega⟩),
      show fillTrace u w.testBit n=w.testBit n from h.2 ⟨n,by omega⟩]
  rw [←z j (by omega),Repeat.unpacked]

theorem fill (h : Rest u x l) : ∀j<l, fillTrace u x j=x j := by
  intro j a
  have g := fillLocalMany (x:=Repeat.unscan u x) (y:=x) h u j a
  rw [Repeat.packed] at g
  exact g.symm

theorem cross_twice (h : result u b=b) :
    Profile.cross (doubled u) b=doubled (Profile.cross u b) := by
  have r (p q : Trace) (c : Bool) :
      Profile.cross (p++q) c=Profile.cross p c ++ Profile.cross q (result p c) := by
    induction p generalizing c with
    | nil => rfl
    | cons a p ih =>
      rw [List.cons_append,Profile.cross,Profile.cross,result,List.cons_append,ih]
  rw [doubled,doubled,r,h]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Return
