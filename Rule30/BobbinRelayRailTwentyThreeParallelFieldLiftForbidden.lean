import Rule30.BobbinRelayRailTwentyThreeParallelFieldLiftTable

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
An invariant excludes short temporal factors. Each forbidden word has only predecessors that already contain a shorter or independently forbidden factor.
-/

namespace Field.Lift
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

structure Book where
  blocked : Table
  witness : Table
  back : Table
  rank : Table
  front : Table

namespace Book

def avoidStart (x : Nat) :=
  verify (fun t => word clock t (x%32) != x/32) 0 12

def avoid (book : Book) (n w : Nat) :=
  let c := book.witness.find (32*w+n)
  let j := c/32
  let m := c%32
  decide (j+m≤n) && book.blocked.has (32*(w / 3^(n-(j+m)) % 3^m)+m)

def respects (book : Book) (x : Nat) := oneOf fun z =>
  backward (x%32) (x/32) z (book.avoid (x%32))

def Clean (book : Book) (a : Ray) :=
  ∀ (t n : Nat), n<32 → book.blocked.has (32*word a t n+n)=false

variable {book : Book} {a : Ray} {b : Bool} {d n : Nat}

theorem shiftClock (t n : Nat) : word clock (t%12) n=word clock t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [word,word,ih]
    simp only [clock,Nat.mod_add_mod]

theorem initialClean (g : book.blocked.all avoidStart=true) : book.Clean clock := by
  intro t n hn
  apply Bool.eq_false_iff.mpr
  intro z
  have p := Table.test g z
  have r : (word clock (t%12) ((32*word clock t n+n)%32) !=
      (32*word clock t n+n)/32)=true :=
    entry (f:=fun j => word clock j ((32*word clock t n+n)%32) !=
      (32*word clock t n+n)/32) p (Nat.zero_le _) (by omega)
  rw [show (32*word clock t n+n)%32=n by omega,
    show (32*word clock t n+n)/32=word clock t n by omega,shiftClock] at r
  simp at r

theorem notAvoid (h : book.Clean a) (t n : Nat) :
    book.avoid n (word a t n)=false := by
  let c := book.witness.find (32*word a t n+n)
  have l : c%32<32 := Nat.mod_lt _ (by decide)
  by_cases p : c/32+c%32≤n
  · have r := h (t+c/32) _ l
    rw [←slice a t n (c/32) (c%32) p] at r
    simp only [avoid,c] at r ⊢
    rw [r,Bool.and_false]
  simp only [avoid]
  exact Bool.and_eq_false_iff.mpr (Or.inl (decide_eq_false p))

theorem cleanMove (g : book.blocked.all book.respects=true) (p : Cycle (move a b) (d+1))
    (l : Legal a) (h : book.Clean a) : book.Clean (move a b) := by
  intro t n hn
  rw [←repeats p t,←Nat.add_assoc]
  apply Bool.eq_false_iff.mpr
  intro z
  have u := Table.test g z
  generalize e : word (move a b) (t+d+1) n=x at u
  rw [respects,show (32*x+n)%32=n by omega,show (32*x+n)/32=x by omega,←e] at u
  have f := checked (t:=t+d) (b:=b) l (choose u (move a b (t+d)))
  rw [notAvoid h] at f
  contradiction

theorem pristine (g : book.blocked.all avoidStart=true) (q : book.blocked.all book.respects=true)
    (x : Tape) (i : Nat) : book.Clean (ray x i) := by
  induction i with
  | zero => exact initialClean g
  | succ i ih =>
    obtain ⟨d,l,p⟩ := period x (i+1)
    cases d with
    | zero => omega
    | succ d => exact cleanMove q (b:=x i) p (legal _ _) ih

end Book

end Field.Lift

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
