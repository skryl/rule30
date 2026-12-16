import Rule30.MarchChoice

namespace Rule30.MovingReel.March.Choice
open Mask (Gates plan)
open Log (Tape)
open Tap (ask drive)
open Toggle (frame boot)
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option Elab.async false

variable {n k j : Nat} {a b q : Bool}

/-! One observation and a carry update in both implementations. -/
variable (m : Bool) (s : Script) (q : Bool) (k : Nat)

def pick (m : Bool) (s : Script) (q : Bool) (k : Nat) :=
  if m then gate m (4*k+2) (state m s q (4*k+2)) ^^ (s k).low
  else gate m (4*k+3) (state m s q (4*k+3))

theorem cycle (i : Nat) : program m (4*k+i)=program m i := by
  unfold program
  rw [show (4*k+i)%4=i%4 by omega]

theorem inputs :
    line s (4*k)=(s k).low ∧ line s (4*k+1)=(s k).high ∧
    line s (4*k+2)=(s k).low ∧ line s (4*k+3)=(s k).last := by
  unfold line
  rw [show 4*k%4=0 by omega,show (4*k+1)%4=1 by omega,
    show (4*k+2)%4=2 by omega,show (4*k+3)%4=3 by omega,
    show 4*k/4=k by omega,show (4*k+1)/4=k by omega,
    show (4*k+2)/4=k by omega,show (4*k+3)/4=k by omega]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem block :
    (pick m s q k,(state m s q (4*(k+1))).2)=
      ((s k).out (state m s q (4*k)).2,(s k).next (state m s q (4*k)).2) := by
  rw [←logic m,Nat.mul_succ]
  obtain ⟨a,b,c,d⟩ := inputs s k
  have e : program m (4*k)=program m 0 := cycle m k 0
  simp only [pick,gate,Nat.add_succ,Nat.add_zero,state,a,b,c,d,e,
    cycle m k 1,cycle m k 2,cycle m k 3]
  rfl

theorem back : (state m s q (4*k)).2=carry s q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [carry,←ih]
    exact congrArg Prod.snd (block m s q k)

theorem answer : pick m s q k=(s k).out (carry s q k) := by
  rw [←back m]
  exact congrArg Prod.fst (block m s q k)

end Rule30.MovingReel.March.Choice
