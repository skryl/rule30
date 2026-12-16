import Rule30.CompassQueueFlareReelTwinResult

/-! One external operation clears site 9 and sets site 13. The two-pair branch already has its auxiliary bit high. The one-pair branch enters a fixed launch profile. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin.Press

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

open Packet (Has evolve)
variable {f : Nat → Row} {d k m i j t r s : Nat} {x : Row}
open Latch (Pool Round)
variable {a b : Bool}

/-- Same two assigned values, independent of occupancy. -/
def push (x : Row) : Row := fun i => if i=9 then false else if i=13 then true else x i
def cut (f : Nat → Row) (s t : Nat) :=
  if t<s+1 then f t else run (push (f (s+1))) (t-(s+1))

theorem untouched (f : Nat → Row) (e : t≤s) : cut f s t=f t := by rw [cut,if_pos (by omega)]
theorem pressed (f : Nat → Row) (s : Nat) : cut f s (s+1)=push (f (s+1)) := by
  rw [cut,if_neg (by omega),Nat.sub_self,run]
theorem later (f : Nat → Row) (s t : Nat) : cut f s (s+1+t)=run (push (f (s+1))) t := by
  rw [cut,if_neg (by omega),Nat.add_sub_cancel_left]

theorem ongoing (f : Nat → Row) (e : s<t) : cut f s (t+1)=Rule30.step (cut f s t) := by
  rw [cut,if_neg (by omega),cut,if_neg (by omega),
    show t+1-(s+1)=t-(s+1)+1 by omega,run]

theorem pure_cut (h : Pool f) (k : Nat) :
    cut f (pairTime k)=Latch.once f (1+2*k) := by
  have u : pairTime k+1=Latch.early (1+2*k) := by unfold pairTime Latch.early Latch.start;omega
  have a : f (pairTime k+1) 9=true := by rw [u];exact (h.high _).2.1
  have b : f (pairTime k+1) 13=true := by
    rw [h _ _ (by decide),same (j:=38+13+39*7) (by unfold pairTime;omega)];rfl
  have g : push (f (pairTime k+1))=Copy.flip (f (pairTime k+1)) 9 := by
    funext y
    rw [push,Copy.flip]
    by_cases e : y=9
    · rw [if_pos e,if_pos e,e,a];rfl
    rw [if_neg e,if_neg e]
    split
    · subst y;exact b.symm
    rfl
  funext t
  rw [cut,Latch.once,Latch.change,←u,g]

private theorem mask :
    Latch.hold 1 &&& Center.Masks.repeatBlock 128 (2^42) 7=Latch.hold 1 := by decide +kernel

theorem seven (h : Latch.Guard x 1) : word x 6 7=42 := by
  have z := congrArg (fun q : Nat => q.testBit (word x 6 14)) mask
  dsimp only at z
  rw [Nat.testBit_and,h.2,Bool.true_and,Center.Masks.repeat_bit,Nat.testBit_two_pow,
      Bool.and_eq_true] at z
  exact (Port.shrink _ _ 14 7 (by decide)).symm.trans (of_decide_eq_true z.2).symm

theorem raw (h : Latch.Guard x 1) : x 9=true :=
  (word_bit _ 6 (show 3<7 by decide)).symm.trans (by rw [seven h];rfl)

theorem local_bits (h : Latch.Guard x 1) : word (push x) 6 8=162 := by
  have z (j : Nat) (l : j<7) : x (6+↑j)=(42:Nat).testBit j :=
    (word_bit x 6 l).symm.trans (by rw [seven h])
  have a : x 6=false := z 0 (by decide)
  have b : x 7=true := z 1 (by decide)
  have c : x 8=false := z 2 (by decide)
  have d : x 10=false := z 4 (by decide)
  have e : x 11=true := z 5 (by decide)
  have g : x 12=false := z 6 (by decide)
  simp only [word,push,Int.reduceAdd,Int.reduceEq,Bool.false_eq_true,if_true,if_false,a,b,c,d,e,g]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin.Press
