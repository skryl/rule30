import Rule30.CompassBellApertureSevenSoundPortRivetRepriseEdit

/-! The first and second generated taps both matter, in different
ways. Removing the first changes timing. Removing the second
eliminates the report. The later one stays decisive even if the
indicated downstream trace of the earlier one is removed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reprise.Compact
open Compass.Pulse (Word)

variable (n : Nat)

theorem removal {j t i : Nat} (e : (sender n true).E+t=Queue.launch j [true])
    (q : (sender n true).tap (j+1)=root n+↑i) (r : Nat) (u : Word) :
    ¬(sender n true).parse (track (call n (2*t) i) (2*t)) r (true::u)=true := by
  apply Fork.noOne e _ r u
  have f (a : Int) : (sender n true).row t a=run (seed n) (2*t) (a+↑(2*t:Nat)) := rfl
  rw [q]
  constructor
  · rw [track,call,Pin.change,if_neg (by omega),Nat.sub_self,run,Sentry.flip,
      Tower.trial,if_pos rfl,f]
    simp
  intro a h
  rw [track,call,Pin.change,if_neg (by omega),Nat.sub_self,run,Sentry.flip,
    Tower.trial,if_neg (by omega),f]

theorem affected (r : Nat) (u : Word) :
    ¬(sender n true).parse (track (call n 98 15) 98) r (true::u)=true ∧
    ¬(sender n true).parse (track (call n 882 0) 882) r (true::u)=true :=
  ⟨removal n (j:=3) (t:=49) (i:=15) rfl (taps n true).2.1 r u,
    removal n (j:=6) (t:=441) (i:=0) rfl (taps n true).2.2 r u⟩

theorem firstRetry :
    let x := board n true
    let c := sender n true
    c.Mark 1 0 (track (run x) 98) ∧
      run x 98 (c.tap 4+98)=true ∧
      call n 98 15 98=Sentry.flip (run x 98) (c.tap 4+98) ∧
      Heard (call n 98 15) (124596+1677*n) := by
  refine ⟨(command n 1).2.1,?_,?_,suppressed n⟩
  · rw [(taps n true).2.1]
    exact (contacts n true).2.1
  rw [(taps n true).2.1,call,Pin.change,if_neg (by decide),Nat.sub_self,run]
  rfl

set_option maxRecDepth 2600 in
theorem nextRetry :
    let x := board n true
    let c := sender n true
    c.Mark 1 0 (track (run x) 882) ∧
      run x 882 (c.tap 7+882)=true ∧
      call n 882 0 882=Sentry.flip (run x 882) (c.tap 7+882) ∧
      Steady (call n 882 0) := by
  have a : (sender n true).tap 7=root n := by simpa using (taps n true).2.2
  refine ⟨(command n 2).2.1,?_,?_,veto n⟩
  · rw [a]
    exact (contacts n true).2.2
  rw [a,call,Pin.change,if_neg (by decide),Nat.sub_self,run,Int.natCast_zero,Int.add_zero]
  rfl

theorem rearmed (b : Bool) (j : Nat) (l : b=true → 13*j+4<127469+1677*n) :
    Miss (run (board n b) (13*j)) := by
  induction j with
  | zero =>
    have a := Fork.westward (finite n b).1 (13*(n+1)-1)
    rw [show 533*↑(n+1:Nat)-(41:Int)*↑(13*(n+1)-1:Nat)=41 by omega] at a
    have g := (Reef.normal (a.phase (by omega))).toReady
    apply miss g
    apply Bool.eq_false_iff.mpr
    intro e
    have p := g.report.alarm.mpr e
    cases b
    · exact (negative n _).silent p
    exact ((ordinary n).before _ (by omega)).silent p
  | succ j ih =>
    have a := (ih (fun e=>by have := l e;omega)).renew.toReady
    rw [←run_add,←Nat.mul_succ] at a
    apply miss a
    apply Bool.eq_false_iff.mpr
    intro e
    have p := a.report.alarm.mpr e
    rw [←run_add] at p
    cases b
    · exact (negative n _).silent p
    exact ((ordinary n).before _ (l rfl)).silent p

theorem marked (b : Bool) :
    Halts CTS.next target.marked (CTS.initial program [b]) ↔ b=true := by
  cases b with
  | true => exact iff_of_true ⟨0,rfl,rfl⟩ rfl
  | false =>
    refine iff_of_false ?_ Bool.false_ne_true
    rintro ⟨i,h⟩
    cases i with
    | zero => exact Bool.false_ne_true (Option.some.inj h.2)
    | succ m =>
      have a : Siren.after (CTS.initial program [false]) (m+1)=Seal.state target 1 [] := by
        rw [Nat.add_comm,Siren.add]
        exact Seal.frozen target 1 m
      change target.marked (Siren.after (CTS.initial program [false]) (m+1)) at h
      rw [a] at h
      have := h.2
      contradiction

theorem sound (b : Bool) :
    Sound.alarmBit.eventually (board n b) ↔
      Halts CTS.next target.marked (CTS.initial program [b]) := by
  rw [marked]
  cases b
  · exact iff_of_false (fun ⟨i,h⟩=>(negative n i).silent h) Bool.false_ne_true
  exact iff_of_true ⟨_,(ordinary n).first.1⟩ rfl

end Reprise.Compact

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
