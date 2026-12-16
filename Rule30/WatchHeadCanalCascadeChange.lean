import Rule30.WatchHeadCanalCascadeContact

/-! The one-cell comparison bypasses all five extra waits
after the sender's four-symbol tape has already emptied. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cascade
open Meter.Thirteen
open Meter.Thirteen.Link (bearing)
open Meter.Thirteen.Cycle (date)

def fastTime (n : Nat) := 1703+1677*n

variable {x : Row} {n t : Nat}

theorem resumed (x : Row) (n i : Nat) :
    copy x n (48+i)=run (reset x n) i := by
  rw [copy,if_neg (by omega),show 48+i-48=i by omega]

theorem Start.fast (h : Start x n all all) :
    Pulse (copy x n (fastTime n)) 0 ∧ ∀i<fastTime n,¬hit (copy x n i) 0 := by
  have r := deliver h.short.1 h.short.2 (13*(n+1)-1)
  rw [show bearing n-41-41*↑(13*(n+1)-1:Nat)=0 by unfold bearing;omega] at r
  rw [show fastTime n=48+(107+129*(13*(n+1)-1)) by unfold fastTime;omega,resumed]
  refine ⟨r.2,?_⟩
  intro i l
  by_cases e : i<48
  · rw [copy,if_pos e,←show bearing n-41-41*↑(13*(n+1)-1:Nat)=0 by unfold bearing;omega]
    exact h.prepared.1.dark _ _ e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  rw [resumed]
  exact r.1.2 _ (by omega)

theorem Start.beforeFast (h : Start x n all all) (l : t≤fastTime n) :
    Lower (copy x n t) 0 (11+t) := by
  induction t with
  | zero =>
    have r := Fork.westward h.1 (13*(n+1))
    rw [show bearing n-41*↑(13*(n+1):Nat)=0 by unfold bearing;omega] at r
    exact r.phase (by omega)
  | succ i ih =>
    by_cases e : i+1=48
    · rw [e,resumed x n 0]
      have r := Fork.westward h.modified.1 (13*(n+1)-1)
      rw [show bearing n-41-41*↑(13*(n+1)-1:Nat)=0 by unfold bearing;omega] at r
      exact r.phase (by omega)
    have k : copy x n (i+1)=Rule30.step (copy x n i) := by
      by_cases v : i<48
      · rw [copy,if_pos (by omega),copy,if_pos v];rfl
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt v)
      rw [Nat.add_assoc,resumed,resumed];rfl
    rw [k,←Nat.add_assoc]
    exact (ih (by omega)).next (h.fast.2 _ l)

theorem Start.changed (h : Start x n all all) :
    Cycle.Miss (copy x n) (fastTime n+8) := by
  let j := Link.lap n+1
  have e : date j+5=fastTime n := by unfold j date Link.lap fastTime;omega
  have k : Fire (copy x n (date j+5)) := by
    rw [e]
    exact ⟨h.fast.1.1,h.fast.1.now.2⟩
  have s : ∀i<date j+5,copy x n i (-3)=beat 3 i :=
    fun i l => h.beforeFast (by omega) 3
  have r (i : Nat) : copy x n (date j+5+i)=run (copy x n (date j+5)) i := by
    have v : 48≤date j+5 := by unfold date j Link.lap;omega
    obtain ⟨z,w⟩ := Nat.exists_eq_add_of_le v
    rw [w,Nat.add_assoc,resumed,resumed,run_add]
  rw [show fastTime n+8=date j+13 by omega]
  exact (Cycle.fromZero s k r).2.2.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cascade
