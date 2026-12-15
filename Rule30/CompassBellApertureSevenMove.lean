import Rule30.CompassBellApertureSevenTrain
import Rule30.CompassBellApertureSevenStripe

/-!
Translation by one period preserves the quiet prefix of a run. A
certified disturbance therefore has the same 70-tick transit time
across each preceding period of ether.
-/
namespace Rule30.Watched.Control.Seven.Edge
open FeedRail

theorem laid (x : Nat) : row (extend x)=shift 15 (row x) := by
  funext i
  rw [shift,row,row]
  by_cases e : i≤0
  · rw [left _ _ e,left _ _ (by omega),wall,wall,
      show (i-↑(15:Nat))%15=i%15 by omega]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [right]
  by_cases l : j<15
  · rw [left _ _ (by omega),extend,Motion.bottom _ _ _ j l]
    exact (show ∀ k : Fin 15,
      brick.testBit k.val=wall 0 (1+↑k.val-↑(15:Nat)) by decide +kernel) ⟨j,l⟩
  rw [show (1+↑j:Int)-↑(15:Nat)=1+↑(j-15:Nat) by omega,right,
    ←show extend x >>> 15=x from Motion.trim _ _ _,Nat.testBit_shiftRight,
    show 15+(j-15)=j by omega]
  rw [show extend x >>> 15=x from Motion.trim _ _ _]

theorem wallStep {x t z : Nat} (h : Gap (row x) t (row z)) :
    Gap (row (extend x)) t (row (extend z)) := by
  rw [laid,laid]
  constructor
  · rw [moved,h.eq]
  intro j g
  have l : Live j (run (row x) j) := by
    induction j with
    | zero => exact ⟨fun _ a => left _ _ a,h.silent _ g⟩
    | succ i ih => exact ⟨restores (ih (by omega)),h.silent _ g⟩
  rw [moved,Watched.alarm_iff,shift,shift,l.stable _ (by decide),l.stable _ (by decide)]
  have q : ¬alarm.fires (wall j) := fun f => silent ⟨j,by rw [ether];exact f⟩
  rw [Watched.alarm_iff] at q
  exact q

theorem train_step (n x : Nat) : train n (extend x)=train (n+1) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [train,ih]
    rfl

theorem transport {x t z : Nat} (n : Nat) (h : Gap (row x) t (row z)) :
    Gap (row (train n x)) t (row (train n z)) := by
  induction n with
  | zero => exact h
  | succ n ih => exact wallStep ih

theorem delay {x : Nat} (h : x%2^67=stone) (n : Nat) :
    First (row (train n x)) (70*n) := by
  induction n generalizing x with
  | zero =>
    refine ⟨(gate x).mpr (Match.same h 0 (by decide)),?_⟩
    intro i l;omega
  | succ n ih =>
    obtain ⟨z,v,g⟩ := travel h
    rw [Nat.mul_succ,Nat.add_comm (70*n) 70,←train_step]
    exact (transport n g).completes (ih v)

end Rule30.Watched.Control.Seven.Edge
