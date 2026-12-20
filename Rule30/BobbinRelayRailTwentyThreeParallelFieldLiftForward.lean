import Rule30.BobbinRelayRailTwentyThreeParallelFieldLiftReverse

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Forward closure inside the preimage invariant. Only the twelve-periodic temporal factors survive.
-/

namespace Field.Lift
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

namespace Book

def opens (book : Book) (x : Nat) (b : Bool) :=
  let r := forward 16 x b
  !book.back.has r || book.front.has r

def checkFront (book : Book) (x : Nat) :=
  (last (x/3^3) == last (x/3^15)) && book.opens x false && book.opens x true

structure Valid (book : Book) : Prop where
  legalAtStart : book.blocked.all avoidStart=true
  legalStep : book.blocked.all book.respects=true
  arrival : start book.back=true
  preimage : book.back.all book.checkBack=true
  launch : start book.front=true
  image : book.front.all book.checkFront=true

variable {book : Book} {a : Ray} {b : Bool} {d : Nat}

theorem later (p : Valid book) (h : Within book.front a)
    (u : Cycle (move a b) (d+1)) (g : Within book.back (move a b)) :
    Within book.front (move a b) := by
  intro t
  apply skip u book.front.has _ t
  intro j
  have e := Table.test p.image (h (j+1))
  simp only [checkFront,Bool.and_eq_true] at e
  have q : book.opens (word a (j+1) 16) (move a b j).bit := by
    cases (move a b j).bit
    · exact e.1.2
    exact e.2
  simp only [opens,advanced,g (j+1),Bool.not_true,Bool.false_or] at q
  exact q

theorem clocked (p : Valid book) (h : Within book.front a) : Cycle a 12 := by
  intro t
  have e := Table.test p.image (h t)
  simp only [checkFront,Bool.and_eq_true,beq_iff_eq] at e
  have j (m n : Nat) : word a t (m+n)/3^n=word a t m := by
    rw [extend,Nat.mul_comm,Nat.add_comm,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.div_eq_of_lt (bound _ _ _),
      Nat.zero_add]
  have k := e.1.1
  change last (word a t (13+3)/3^3)=last (word a t (1+15)/3^15) at k
  rw [j,j] at k
  exact (top _ _ 12).symm.trans (k.trans (top _ _ 0))

theorem inside (p : Valid book) (x : Tape) (n : Nat) (h : Within book.back (ray x n)) :
    ∀i≤n, Within book.front (ray x i) := by
  induction n with
  | zero =>
    intro i hi
    rw [show i=0 by omega]
    exact startWithin p.launch
  | succ n ih =>
    have q := pristine p.legalAtStart p.legalStep x n
    obtain ⟨j,l,u⟩ := period x n
    cases j with
    | zero => omega
    | succ j =>
      have r := earlier p.preimage (b:=x n) (legal _ _) q u h
      intro i hi
      by_cases v : i≤n
      · exact ih r _ v
      rw [show i=n+1 by omega]
      obtain ⟨k,f,z⟩ := period x (n+1)
      cases k with
      | zero => omega
      | succ k => exact later p (b:=x n) (ih r n (by omega)) z h

theorem noLift (p : Valid book) (x : Tape) (n : Nat) (h : ray x n=clock) :
    ∀i≤n, Cycle (ray x i) 12 := by
  have g : Within book.back (ray x n) := h.symm ▸ startWithin p.arrival
  exact fun i hi => clocked p (inside p x n g i hi)

end Book

end Field.Lift

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
