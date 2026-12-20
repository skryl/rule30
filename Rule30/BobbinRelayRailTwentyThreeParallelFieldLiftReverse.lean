import Rule30.BobbinRelayRailTwentyThreeParallelFieldLiftForbidden

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A nonincreasing finite rank on successive overlapping factors excludes branches off the recurrent graph. Periodicity forces equality at every step.
-/

namespace Field.Lift
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

namespace Book

def Within (tab : Table) (a : Ray) := ∀t,tab.has (word a t 16)=true

def admits (book : Book) (x : Nat) :=
  let p := book.rank.find (x%3^15)
  let q := book.rank.find (x/3)
  book.avoid 16 x || (decide (p≤q) && (decide (p<q) || book.back.has x))

def checkBack (book : Book) (x : Nat) := oneOf fun z =>
  !book.back.has (digit z*3^15+x/3) || backward 16 x z book.admits

variable {book : Book} {a : Ray} {b : Bool} {d : Nat}

theorem preceding (a : Ray) (t : Nat) :
    digit (a t)*3^15+word a (t+1) 16/3=word a t 16 := by
  rw [show 16=15+1 by rfl,rest,show 15+1=1+15 by rfl,extend a t 1 15]
  simp [word]

theorem accepts (p : book.back.all book.checkBack=true) (l : Legal a)
    (h : Within book.back (move a b)) (t : Nat) :
    book.admits (word a (t+1) 16)=true := by
  have g := choose (Table.test p (h (t+1))) (move a b t)
  rw [preceding,h] at g
  exact checked l g

theorem constant (f : Nat → Nat) (hd : ∀t,f (t+(d+1))=f t)
    (hle : ∀t,f (t+1)≤f t) (t : Nat) : f t≤f (t+1) := by
  have g (j : Nat) : f (t+1+j)≤f (t+1) := by
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih => exact Nat.le_trans (hle _) ih
  have u := g d
  rw [show t+1+d=t+(d+1) by omega,hd] at u
  exact u

theorem earlier (p : book.back.all book.checkBack=true) (l : Legal a) (q : book.Clean a)
    (u : Cycle a (d+1)) (h : Within book.back (move a b)) : Within book.back a := by
  let f (t : Nat) := book.rank.find (word a (t+1) 15)
  have g (t : Nat) :
      f (t+1)≤f t ∧ (f (t+1)<f t ∨ book.back.has (word a (t+1) 16)=true) := by
    have r := accepts p l h t
    simp only [admits,notAvoid q,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq] at r
    change book.rank.find (word a (t+1) (15+1)%3^15)≤_ ∧ _ at r
    rw [nextWord a (t+1) 15,rest a (t+1) 15] at r
    exact r
  have e (t : Nat) : f (t+(d+1))=f t := by
    unfold f
    rw [show t+(d+1)+1=t+1+(d+1) by omega,repeats u]
  intro t
  apply skip u book.back.has _ t
  intro j
  exact (g j).2.resolve_left (Nat.not_lt_of_le (constant f e (fun i => (g i).1) j))

def start (tab : Table) := verify (fun t => tab.has (word clock t 16)) 0 12

theorem startWithin {tab : Table} (g : start tab=true) : Within tab clock := by
  intro t
  rw [←shiftClock t]
  exact entry (f:=fun j => tab.has (word clock j 16)) g (Nat.zero_le _) (by omega)

end Book

end Field.Lift

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
