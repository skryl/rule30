import Rule30.WatchHeadCanalDualRaw

/-! Each launch can be vetoed at the actual moving mark time.
In both cases a single changed cell restores all future highs
of the original period-eleven oscillator. -/
namespace Rule30.Cable.Dual
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry.Canal
open Tower.Sentry renaming flip → flipCell
open Tower (trial)
open Flare.Column.Heartbeat (pulse lost)
set_option maxRecDepth 4500

variable (n : Nat) (a : Bool)

def interrupt := Fork.cut (clock n a true) (address n+1) (date n a)

theorem interrupted : interrupt n a=flipCell (run (start n a true) (date n a)) (spot n a) := by
  rw [interrupt,Fork.cut,location];rfl

theorem single (i : Int) : interrupt n a i≠run (start n a true) (date n a) i ↔ i=spot n a := by
  by_cases h : i=spot n a <;> simp [interrupted,flipCell,Tower.trial,h]

theorem earlySettled : Guard.Pass (T n) (interrupt n true) 20 false := by
  rw [interrupted]
  apply Guard.early (spot n true) (earlyPlace n) (launched n true)
  · rw [←run_add,early]
    exact sameWest n true true
  · rw [←run_add,early]
    exact opened n true true (Or.inl rfl)
  rw [profile];rfl

theorem lateSettled : Guard.Pass (T n) (interrupt n false) 16 false := by
  have p : ∀i<post n,interrupt n false i=pad n i := by
    intro i l
    rw [interrupted,flipCell,Tower.trial,latePlace,if_neg (by omega),late]
    exact sameWest n false true _ l
  have q : interrupt n false (post n)=false := by
    rw [interrupted,flipCell,Tower.trial,latePlace,if_pos rfl,late,opened _ _ _ (Or.inl rfl)];rfl
  have h := Guard.released (T:=T n) (b:=color n) (x:=interrupt n false) p
  rw [←show post n=Guard.post (T n) from rfl,q] at h
  exact h

theorem silent : Guard.Silent (interrupt n a) (date n a) := by
  cases a
  · exact (lateSettled n).silent rfl
  exact (earlySettled n).silent (by have := early n;unfold T;omega)

def changed (t : Nat) :=
  if t<date n a then run (start n a true) t else run (interrupt n a) (t-date n a)

theorem prior (t : Nat) (h : t<date n a) : changed n a t=run (start n a true) t :=
  if_pos h

theorem after (t : Nat) : changed n a (date n a+t)=run (interrupt n a) t := by
  rw [changed,if_neg (by omega),Nat.add_sub_cancel_left]

theorem timely : date n a<Oscillator.delay (T n) := by
  cases a
  · rw [late];unfold Oscillator.delay T;omega
  have := early n;unfold Oscillator.delay T;omega

theorem restored (t : Nat) : changed n a t 2=pulse t := by
  by_cases h : t<date n a
  · rw [prior _ _ _ h]
    exact (calibrated n a true).unchanged _ (Nat.lt_trans h (timely n a))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  rw [after]
  exact (silent n a).2.2 k

end Rule30.Cable.Dual
