import Rule30.BobbinPinLock

/-! After launch 14, only the final eleven tap ranks can fall west of the permanent silence boundary. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pin
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open QueueVeto.Frontier.Dual (Loaded strip)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {w : Word} {i j k m n t : Nat} {a b : Bool}

theorem bounded (r : Nat) :
    Copper.bottom base (rate*2^r)≤(clock true true).tap r := by
  by_cases l : (clock true true).tap r<Copper.bottom base (rate*2^r)
  · exfalso
    apply Copper.slips (west true true) (dyad r)
    intro i p _
    exact ((clock true true).change r).2 i (Int.lt_of_lt_of_le l p)
  omega

theorem enough (v : Word) (i : Nat) :
    2^(i+1+v.length)≤age i v := by
  rw [age,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have := (Queue.Binary.bounds v).1
  omega

theorem east (h : 14≤i) (l : k+12≤(line source (input true true) i).length) :
    shut≤time true true i ∧ edge<site i k := by
  let r := i+1+k
  have u := bounded r
  have g : 2^(r+12)≤age i (line source (input true true) i) :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold r;omega)) (enough _ _)
  rw [Nat.pow_add,date _ _ (forever i) |>.symm] at g
  have v : 2^15≤2^r := Nat.pow_le_pow_right (by decide) (by unfold r;omega)
  have p : age 0 (input true true)=25 := by decide +kernel
  rw [p] at g
  change shut≤rate*elapsed true true i ∧ edge<
    (clock true true).tap r+↑(rate*elapsed true true i)-base
  rw [show shut=131372 by decide,show edge=10714910 by decide]
  unfold Copper.bottom rate at *
  omega

theorem transferred (p : 14≤i)
    (l : k+12≤(line source (input true true) i).length) :
    (∀ n,¬Watched.alarm.fires (changed i k n)) ∧
    changed i k (time true true (i+k)) (site (i+k) 0)≠
      run (row true true) (time true true (i+k)) (site (i+k) 0) := by
  have d := east p l
  have q := (arrives (show i≤i+k by omega)).1
  rw [Nat.add_sub_cancel_left] at q
  exact ⟨lateEdit d.1 d.2,q⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Pin
