import Rule30.WatchHeadCanalCompareControl
import Rule30.Front

/-! A time shift between two fresh negative inputs would have to
be a multiple of 533. The rightmost change moves at unit speed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare

theorem eastPort (m n : Nat) (p : m≤n) :
    Rightmost (board .gt m n) base (origin n+61) := by
  have s : firstPort .gt m=origin m+55 := rfl
  have t : secondPort .gt n=origin n+61 := rfl
  constructor
  · rw [literal,t,if_pos (Or.inr rfl)]
    simp
  intro i l
  rw [literal,s,t,if_neg]
  unfold origin at *
  omega

private theorem periodicRow (t : Nat) (i : Int) :
    run base t (i+533)=run base t i := by
  induction t generalizing i with
  | zero =>
    rw [run,base,base,show (i+533-1)%533=(i-1)%533 by omega]
  | succ t ih =>
    rw [run,Rule30.step,Rule30.step,show i+533-1=i-1+533 by omega,
      show i+533+1=i+1+533 by omega,ih,ih,ih]


private theorem returnBase (d : Nat) (b : Int)
    (h : ∀ i>b,run base d i=base i) : run base d=base := by
  have q (k : Nat) : ∀ i : Int, b<i+533*↑k → run base d i=base i := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      intro i e
      rw [←periodicRow d,ih _ (by omega)]
      exact periodicRow 0 i
  exact funext fun i => q (b+1-i).toNat i (by omega)

theorem jump {m n r s d : Nat} (p : m≤n) (q : r≤s)
    (e : run (board .gt m n) d=board .gt r s) :
    d=0 ∨ 533≤d := by
  have a := (eastPort m n p).after d
  have c := eastPort r s q
  rw [e] at a
  have g : run base d=base := by
    apply returnBase d (max (origin n+61+d) (origin s+61))
    intro i h
    rw [←a.2 i (by omega),c.2 i (by omega)]
  rw [g] at a
  have z := a.unique c
  unfold origin at z
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare
