import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochStation
import Rule30.LampStopBorrowToggleResumeFinite
import Rule30.GridRevisitPhaseForkWakeSubtractHoldDistancePins

/-!
A finite sequence of stationary additions with an alternating western
tail. Its final bit persists through the last register read. The carry
detector has no further matches after the end of the program.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Station.Finite
open LampStop.Borrow.Toggle
open LampStop.Borrow
open HiddenTile.Restart (Past)
open HiddenFollow.Pair (Bits)
open Dense (mark)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

def endRow (f : Program) (m : Nat) := Closed.strip (tape (prepend f)) 2 (4*m+2)
def install (x : Row) (j : Int) (p t : Nat) (d : Bool) (f : Program) (m : Nat) :=
  Switch.mount x j p t d (endRow f m)
def limit (t m : Nat) : Int := -23-96*↑(4*m+2:Nat)-68-4*↑(mark t)

variable {x : Row} {j : Int} {p t k : Nat} {c : Bool}

theorem enter (h : Fetch.Signal x j p (t+34*(8*k)) c) (d : Bool) (f : Program) (m : Nat) :
    Resume.Finite.At (run (install x j p t d f m) (mark t+17))
      (prepend f) (!(bit k d)) (m+1) 2 := by
  apply Resume.Finite.enter _ rfl (by omega)
  rw [bit,Bool.not_not,show 4*(m+1)-2=4*m+2 by omega]
  exact Switch.enter h _ _

theorem register (h : Fetch.Signal x j p (t+34*(8*k)) c)
    (d : Bool) (f : Program) (m n : Nat) (l : n≤m) :
    run (install x j p t d f m) (start t n) (-19)=Toggle.value f (bit k d) n := by
  have a := Resume.Finite.register (enter h d f m) (48+96*n) (n+1) (by omega) (by omega)
  rw [←run_add,show mark t+17+(48+96*n)=start t n by unfold start;omega,
    advance,Bool.not_not] at a
  exact a

theorem watch (h : Fetch.Signal x j p (t+34*(8*k)) c)
    (d : Bool) (f : Program) (m r : Nat) :
    Watch.detector.fires (run (install x j p t d f m) (mark t+17+r)) ↔
      ∃n,n<m ∧ r=72+96*n ∧ Toggle.value f (bit k d) n=true ∧ f n=true := by
  rw [run_add,Resume.Finite.watch (enter h d f m)]
  constructor
  · rintro ⟨w,u,g,a⟩
    let n := (r-72)/96
    have q : (24*2+r)/96=n+1 := by unfold n;omega
    rw [q,advance,Bool.not_not] at g
    rw [q,prepend] at a
    exact ⟨n,by unfold n;omega,by unfold n;omega,g,a⟩
  rintro ⟨n,z,rfl,u,v⟩
  rw [show (24*2+(72+96*n))/96=n+1 by omega,advance,Bool.not_not,prepend]
  exact ⟨by omega,by omega,u,v⟩

theorem west (x : Row) (j : Int) (p t : Nat) (d : Bool) (f : Program) (m : Nat) :
    Past (install x j p t d f m) (limit t m) := by
  have a : Past (Switch.initial d (endRow f m)) (-23-96*↑(4*m+2:Nat)-68) := by
    intro i l
    rw [Switch.initial,if_pos (by omega)]
    exact (Closed.fixed _ 2 (4*m+2)).underneath (j:=-23) (by omega) _ 17 i (by omega)
  intro i l
  unfold limit at l
  rw [install,Switch.west _ (by omega)]
  exact a.underneath (j:=-4) (by omega) _ (mark t) i l

def board (a b : Bits) (c : Bool) (n r : Nat) (d : Bool) (f : Program) (m : Nat) :=
  install (Distance.Alarm.cropped a b c n r [] (fun _=>false))
    (Distance.point n) (Distance.phase n) (Distance.nominal n) d f m

theorem blank (a b : Bits) (c : Bool) (n r : Nat) (d : Bool) (f : Program) (m : Nat)
    (i : Int) (l : Distance.Alarm.wall n r≤i+Switch.shift (Distance.point n) (Distance.nominal n)) :
    board a b c n r d f m i=false := by
  rw [board,install,Switch.east _ (by
    unfold Distance.Alarm.wall at l
    have w : Distance.point n≤0 := by unfold Distance.point Half.source;omega
    omega),Distance.Alarm.cropped,if_neg (by omega)]

theorem test (a b : Bits) (c : Bool) (n r : Nat) (d : Bool) (f : Program) (m u : Nat) :
    Watch.detector.fires (run (board a b c n r d f m) (mark (Distance.nominal n)+17+u)) ↔
      ∃i,i<m ∧ u=72+96*i ∧ Toggle.value f (bit (Distance.count a b n r) d) i=true ∧
        f i=true :=
  watch (Distance.Alarm.signal a b c n r [] (fun _=>false)) d f m u

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Station.Finite
