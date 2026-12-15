import Rule30.DoubleRelayPortColumnClock

/-! At any sixth pass, reverse the just-written bit. With the original
western tape, the new packet triggers the same complete column as the
short computation. The alarm is an ordinary sliding window. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Column
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open PeriodTest
open Beat (trace)

def writeTime (k : Nat) := 39396*k+663
def returnTime (k : Nat) := 39396*k+6566
def packet (k : Nat) := run (launch 1 false) (writeTime k)
def changed (k t : Nat) := splice (launch 1 false) (writeTime k) t (-535)

theorem writing (k : Nat) : Slot 1 (6*k) (packet k) (pending false) := by
  have h := (loaded 1 false).advance (6*k)
  rw [Nat.zero_add,←run_add,show 663+6566*(6*k)=writeTime k by unfold writeTime;omega,
    show pending false=loop 4 from rfl,offset _ _ _ _ (by decide)] at h
  have e : loop (4+6*k)=pending false := by
    unfold loop;rw [show (4+6*k)%6=4 by omega];rfl
  rw [e] at h
  exact h

theorem signal (k : Nat) :
    packet k (-301)=false ∧ flip (packet k) (-301)=true ∧
    run (packet k) 5903 7=false ∧ run (flip (packet k)) 5903 7=true ∧
    Pent.read (run (packet k) 12469)=2 ∧ Pent.read (run (flip (packet k)) 12469)=1 ∧
    (∀ j,flip (packet k) j≠packet k j ↔ j= -301) ∧
    (∀ n, ∀ j< -2,run (packet k) (6566*n+5903) j=run (flip (packet k)) (6566*n+5903) j) := by
  have a := writing k
  have b := a.switched
  have p : control 1 (6*k)=1 := by
    apply Fin.ext;unfold control Relay.phase;dsimp;omega
  have x := a.consumed
  have y := b.consumed
  dsimp only at x y
  rw [p] at x y
  exact ⟨a.bit.1,b.bit.1,a.bit.2,b.bit.2,x.2.2.2.2.2.2,y.2.2.2.2.2.2,
    one _,a.sameTape b⟩

theorem beforeReturn {k t : Nat} (h : t<returnTime k) :
    changed k t=trace (launch 1 false) t := by
  rw [changed,splice]
  split
  · rfl
  next ge =>
    have a : Answer (packet k) (Stream.tape (board 1) (6*k)) (pending false) := writing k
    have b : Answer (flip (packet k)) (Stream.tape (board 1) (6*k)) (pending true) :=
      (writing k).switched
    have e := b.same a (Stream.supply _ _) (by decide) (t:=t-writeTime k)
      (by unfold returnTime at h;unfold writeTime;omega)
    change trace (flip (packet k)) (t-writeTime k)=_
    rw [e,trace,packet,←run_add,Nat.add_sub_of_le (by omega)]
    rfl

theorem suffix (k t : Nat) :
    changed k (returnTime k+t)=trace finite t ∧
    trace (launch 1 false) (returnTime k+t)=trace live t := by
  have e : returnTime k+t=writeTime k+(5903+t) := by unfold returnTime writeTime;omega
  rw [changed,splice,if_neg (by omega),e,Nat.add_sub_cancel_left,run_add]
  constructor
  · exact aligned (writing k).switched t
  rw [trace,run_add,run_add]
  exact aligned (writing k) t

theorem editDifference (k t : Nat) :
    changed k t≠trace (launch 1 false) t ↔ ∃ n,t=39396*k+14385+6566*n := by
  by_cases u : t<returnTime k
  · exact iff_of_false (fun h => h (beforeReturn u)) (by rintro ⟨n,d⟩;unfold returnTime at u;omega)
  have e := suffix k (t-returnTime k)
  rw [Nat.add_sub_of_le (by omega)] at e
  rw [e.1,e.2,difference]
  unfold returnTime at *
  exact ⟨fun ⟨n,d⟩ => ⟨n,by omega⟩,fun ⟨n,d⟩ => ⟨n,by omega⟩⟩


theorem intervention (k t : Nat) :
    complete (changed k) t ↔ ∃ n,t=39396*k+14392+6566*n := by
  by_cases l : t<returnTime k+10
  · unfold returnTime at l
    refine iff_of_false ?_ (by rintro ⟨n,d⟩;omega)
    intro e
    have z := onePin false t
    rw [launchRow] at z
    have f : complete (trace (launch 1 false)) t := by
      refine ⟨e.1,?_⟩
      intro i
      have r : changed k (t-10+i.val)=trace (launch 1 false) (t-10+i.val) := by
        apply Classical.byContradiction;intro h
        obtain ⟨n,d⟩ := (editDifference k _).mp h
        omega
      rw [←r]
      exact e.2 i
    exact Bool.false_ne_true (z.mp f).1
  have u : complete (changed k) t ↔ complete (trace finite) (t-returnTime k) := by
    rw [complete,complete,and_iff_right (by omega),and_iff_right (by omega)]
    unfold Beat.reads
    apply forall_congr';intro i
    rw [show t-10+i.val=returnTime k+(t-returnTime k-10+i.val) by omega,(suffix k _).1]
  rw [u,exhausted]
  unfold returnTime at *
  exact ⟨fun ⟨n,d⟩ => ⟨n,by omega⟩,fun ⟨n,d⟩ => ⟨n,by omega⟩⟩

theorem sameSetup (t : Nat) : changed 0 t=trace (launch 1 true) t := by
  by_cases l : t<6566
  · rw [beforeReturn (k:=0) (by exact l)]
    by_cases j : t<663
    · exact early (setupCost 1 0) (Stream.start _ (initialBit false)).prepared
        (Stream.start _ (initialBit true)).prepared (by omega)
    have a (b : Bool) : Answer (run (launch 1 b) 663) (Stream.tape (board 1) 0) (pending b) :=
      loaded 1 b
    have h := (a false).same (a true) (Stream.supply _ _) (by decide) (t:=t-663) (by omega)
    rwa [trace,trace,←run_add,←run_add,Nat.add_sub_of_le (by omega)] at h
  have z : t=returnTime 0+(t-6566) := by unfold returnTime;omega
  conv => lhs;rw [z]
  rw [(suffix 0 _).1]
  have g := aligned (n:=0) (loaded 1 true) (t-6566)
  rw [←run_add] at g
  change trace finite (t-6566)=_
  change _=trace finite (t-6566) at g
  rw [←g,trace,←run_add,show 663+5903+(t-6566)=t by omega]
  rfl

theorem setupDifference (t : Nat) :
    trace (launch 1 true) t≠trace (launch 1 false) t ↔ ∃ n,t=14385+6566*n := by
  rw [←sameSetup]
  exact editDifference 0 t

theorem pulse (k n : Nat) :
    let t := 39396*k+14385+6566*n
    changed k t=true ∧ trace (launch 1 false) t=false := by
  dsimp only
  rw [show 39396*k+14385+6566*n=returnTime k+(6566*(n+1)+1253) by unfold returnTime;omega,
    (suffix k _).1,(suffix k _).2,(pairSample _).1,(pairSample _).2]
  exact ⟨decide_eq_true (by omega),rfl⟩

theorem regenerated (k : Nat) :
    let prior := run (launch 1 false) (39396*k+33493)
    Slot 1 (6*k+5) prior (pending true) ∧
    Pent.read (run prior 5903)=pending true ∧
    run prior 6566=packet (k+1) ∧ packet (k+1) (-301)=false := by
  have h := (writing k).advance 5
  have p : future 1 (6*k) (pending false) 5=pending true := by
    rw [show pending false=loop 4 from rfl,offset _ _ _ _ (by dsimp;omega)]
    rfl
  rw [p,packet,←run_add,show writeTime k+6566*5=39396*k+33493 by unfold writeTime;omega] at h
  refine ⟨h,h.returned,?_,(writing _).bit.1⟩
  rw [←run_add,packet,show 39396*k+33493+6566=writeTime (k+1) by unfold writeTime;omega]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Column
