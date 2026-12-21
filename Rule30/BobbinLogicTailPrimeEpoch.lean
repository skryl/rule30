import Rule30.BobbinLogicTailPrimeWeight
import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalPath

/-!
A short plate can consume the low digits of an unbounded pulse count.
The clock after the plate has a longer period. Each marker differs from
the new clock, including on the late branches. Both the clock and the
marker are prefixes of the actual ray history. The next plate and all
later supplies are present at a common time independent of the count.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Crystal (Piece piece film)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

variable {x s : Tape} {n i r k w z : Nat} {a b c h u v : Trace}

/-- Chronological repetition. The carrier is written in its usual time order. -/
def line (a : Trace) (i : Nat) (u : Trace) := film a.reverse i u

theorem rotate (e : b++h=h++c) (i : Nat) (u : Trace) :
    line b i (h++u)=h++line c i u := by
  have f (j : Nat) :
      (Twin.train b.reverse [] j).reverse++h=h++(Twin.train c.reverse [] j).reverse := by
    induction j with
    | zero => rw [Twin.train,Twin.train,List.reverse_nil,List.nil_append,List.append_nil]
    | succ j ih =>
      rw [Twin.train,Twin.train,List.reverse_append,List.reverse_append,List.reverse_reverse,
        List.reverse_reverse,List.append_assoc,e,←List.append_assoc,ih,List.append_assoc]
  rw [line,line,film,film,←List.append_assoc,f,List.append_assoc]

/-- The plate is static. The same cells receive every command and return to their
initial setting on each complete period. A single active check covers the end. -/
theorem apply (e : Steady a b.reverse z w) (l : a.length=b.reverse.length)
    (j : b++h=h++c) (g : Piece u (h++v) w z)
    (hn : 2≤n) (q : Future x n (film a i u)) (d : drop x n=Crystal.plate w z h s) :
    Future (steps x h.length) (n+w) (line c i v) ∧ drop (steps x h.length) (n+w)=s := by
  have p : Piece (film a i u) (line b i (h++v)) w z := g.lift e l i
  rw [rotate j] at p
  exact p.clock hn q d

theorem gather (k i : Nat) :
    stack (k*i)=Twin.train (stack k) [] i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,Nat.add_comm,stack,append_train,Twin.train]
    exact congrArg (stack k++·) ih

theorem input (d : Distance x n (k*i+r)) (m : Mark (steps x (12*(k*i+r))) n u) :
    Future x n (film (stack k) i ((stack r).reverse++u)) := by
  have f : Future x n ((stack (k*i+r)).reverse++u) := by
    apply d.future.join
    rw [List.length_reverse,stack,train_size]
    exact m.future
  rw [stack,Nat.add_comm,append_train,List.reverse_append,List.append_assoc] at f
  rw [film,←gather]
  exact f

namespace Half
def clock := digits "200202000202120121212220"
def start := digits "121222020020200020212012"
def lead := digits "1212220"
def tail (b : Bool) :=
  if b then digits "20020200020212012122" else digits "20020201222"
def load (s : Tape) := Crystal.plate 14 6248 lead s

theorem regular : Steady (stack 2) start.reverse 6248 14 := by
  apply steady <;> decide +kernel

theorem active (b : Bool) :
    Piece ((stack b.toNat).reverse++register false) (lead++tail b) 14 6248 := by
  cases b <;> exact piece (l:=12) (by decide) (by decide +kernel)

theorem run {b : Bool} (hn : 2≤n) (q : Running x n (2*i+b.toNat) false)
    (d : drop x n=load s) :
    Future (steps x 7) (n+14) (line clock i (tail b)) ∧ drop (steps x 7) (n+14)=s :=
  Epoch.apply (c:=clock) regular rfl rfl (active b) hn (input q.pulses q.mark) d

end Half

namespace Quarter
def clock := digits "200212200020201220121202001212120121212020021221"
def start := digits "120200212212002122000202012201212020012121201212"
def lead := digits "12020021221"
def tail : Fin 4 → Trace
  | 0 => digits "200202012220200"
  | 1 => digits "200212200020202001212020020"
  | 2 => digits "200212200020201220121202002120121212120"
  | _ => digits "200212200020201220121202001212120121212121212121212"
def load (s : Tape) := Crystal.plate 10 272 lead s

theorem regular : Steady (stack 4) start.reverse 272 10 := by
  apply steady <;> decide +kernel

theorem active (r : Fin 4) :
    Piece ((stack r.val).reverse++pattern 0) (lead++tail r) 10 272 :=
  piece (l:=8) (by decide +revert +kernel) (by decide +revert +kernel)

theorem run {r : Fin 4} (hn : 2≤n) (q : Weight.State x n (4*i+r.val) 0)
    (d : drop x n=load s) :
    Future (steps x 11) (n+10) (line clock i (tail r)) ∧ drop (steps x 11) (n+10)=s :=
  Epoch.apply (c:=clock) regular rfl rfl (active r) hn (input q.pulses q.marker) d

end Quarter
end Field.Pair.Prime.Epoch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
