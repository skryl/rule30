import Rule30.WatchHeadRearmAlarm

/-! The always-active receiver uses a constant western insert.
After 1,524 sites its western tail is exactly the original period-155
Sentry wall. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Rearm
open Watched.Control (field ground push backward)

def always : Modes := fun _ => true

private def turn (w : Nat) := ((w >>> 1) &&& 524287) ||| ((w &&& 1) <<< 19)

private def column : Nat → Nat × Nat
  | 0 => (0xefeee,0)
  | i+1 =>
    let p := column i
    (turn p.1 ^^^ (p.1 ||| p.2), p.1)

private theorem bit (w t : Nat) :
    (turn w).testBit (t%20)=w.testBit ((t+1)%20) := by
  rw [turn,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
    show 524287=2^19-1 by decide,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft,Nat.testBit_and]
  by_cases h : t%20<19
  · simp [h,show ¬19≤t%20 by omega,show 1+t%20=(t+1)%20 by omega]
  simp [show t%20=19 by omega,show (t+1)%20=0 by omega]

private theorem columns (i t : Nat) : trace always i t=
    ((column i).1.testBit (t%20),(column i).2.testBit (t%20)) := by
  induction i generalizing t with
  | zero => simp [trace,pulse,signal,always,column]
  | succ i ih =>
    simp only [trace,ih,column,Nat.testBit_xor,Nat.testBit_or,bit,push,localRule]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem splice : column 1524=(958*1025,640*1025) := by decide +kernel

theorem exterior (t i : Nat) : west always t (i+1524)=ground t i := by
  have a (k u : Nat) : trace always (k+1524) u=field u k := by
    induction k generalizing u with
    | zero =>
      rw [Nat.zero_add,columns,splice]
      have b : ∀ j : Fin 20,
          ((958*1025:Nat).testBit j.val,(640*1025:Nat).testBit j.val)=field j.val 0 :=
        by decide +kernel
      have e := b ⟨u%20,by omega⟩
      simp only [field,show u%20%10=u%10 by omega] at e
      exact e
    | succ k ih =>
      rw [Nat.succ_add,trace,ih,ih,backward]
      rfl
  exact congrArg Prod.fst (a i t)

theorem unchanged (j i : Nat) : west always (20*j) i=west always 0 i := by
  rw [west,west,columns,columns,show (20*j)%20=0 by omega]

variable {x : Row}

theorem Armed.rearm (h : Armed x always) (j : Nat) : Armed (run x (20*j)) always := by
  constructor
  · intro i
    exact ((h.all (20*j)).1 i).trans (unchanged _ _)
  cases j with
  | zero => exact h.2
  | succ i => exact h.renew _ rfl

theorem Armed.continuous (h : Armed x always) (t : Nat) :
    detector.fires (run x t) ↔ t%20=16 ∧ run x t 9=true := by
  rw [h.alarm,and_iff_right (show always (t/20)=true by rfl)]

theorem Armed.continuous_first (h : Armed x always) (j : Nat) :
    First x (20*j+16) ↔ sample x j=true ∧ ∀ i<j, sample x i=false := by
  simp [h.first,always]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Rearm
