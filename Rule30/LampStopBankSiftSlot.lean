import Rule30.LampStopBankSiftRun
import Rule30.LampStopBankProbe

/-!
Every marker command has the same duration and pitch. Its final
middle plate exposes the selected token's new membership in the
bank. On a selected input this cell still controls the flight.
-/
namespace Rule30.LampStop.Bank.Sift
open TrackSpool.Duo (Action)
open Grid.Revisit.PhaseCounter
set_option Elab.async false
set_option maxHeartbeats 2200000

def token (d : Bool) : Action := ⟨d,fun _ => false⟩
def knob (d : Bool) := if d then Wheel.Op.rotate else Wheel.Op.increment
def seven (d : Bool) : List Wheel.Op :=
  [.increment,.increment,.increment,.increment,.increment,knob d,.increment]

theorem word : ∀d,Wheel.compile (move (token d))=seven d++[knob d] := by
  decide +kernel

theorem send : ∀b d,Wheel.Part.first.send (Wheel.execute (seven d) (pack ⟨b,false⟩))=
    Wheel.Sift.index (b ^^ d) := by decide +kernel

theorem plate (d : Bool) : (knob d).part=Wheel.Sift.part d := by cases d <;> rfl

variable {x w : Row} {j : Int} {b d : Bool}
  (a : Wheel.Edge x j .a (pack ⟨b,false⟩))
  (h : ∀r,r<j → x r=Wheel.tape j (Wheel.compile (move (token d))) w r)
include a h

theorem prepare :
    Wheel.Edge (run x 19408) (j-6860) .b (Wheel.Sift.index (b ^^ d)) ∧
    ∀r,r<j-6860 → run x 19408 r=Wheel.placePart (Wheel.Sift.part d) (j-6860)
      (Wheel.placePart .third (j-7169) w) r := by
  rw [word] at h
  conv at h => intro r l; rhs; rw [Wheel.tape_append]
  obtain ⟨e,g⟩ := Wheel.flow a h
  rw [show (seven d).length=7 from rfl] at e g
  simp only [Wheel.tape,Wheel.block,plate] at g
  obtain ⟨p,k⟩ := Wheel.pass (a:=.first) e g
  rw [send] at p
  rw [←run_add,show Wheel.Part.first.port (j-935*↑(7:Nat))=j-6860 by
    simp only [Wheel.Part.port,Wheel.Part.cost];omega] at p k
  rw [show j-935*↑(7:Nat)-315=j-6860 by omega,
      show j-935*↑(7:Nat)-624=j-7169 by omega] at k
  exact ⟨p,k⟩

theorem read :
    run x 19526 (j-6845)=(d && (b ^^ d)) := by
  obtain ⟨e,g⟩ := prepare a h
  have r := Wheel.Sift.mark e g
  rw [←run_add,show j-6860+15=j-6845 by omega] at r
  exact r

def changed (x : Row) (j : Int) := Wheel.Edit.flip (run x 19526) (j-6845)

theorem recover (k : d=true) :
    Wheel.Edge (run (changed x j) 1650) (j-7480) .a (pack ⟨b,false⟩) ∧
    ∀r,r<j-7480 → run (changed x j) 1650 r=w r := by
  subst d
  obtain ⟨e,g⟩ := prepare a h
  obtain ⟨m,r⟩ := Wheel.Sift.recover e g
  rw [show j-6860-309=j-7169 by omega] at m r
  obtain ⟨p,f⟩ := Wheel.pass (a:=.third) m r
  have loc : Wheel.Part.third.port (j-7169)=j-7480 := by
    simp only [Wheel.Part.port,Wheel.Part.cost];omega
  rw [←run_add,loc,Wheel.Sift.changed,←run_add,show j-6860+15=j-6845 by omega] at p f
  rw [show Wheel.Part.third.send (Wheel.Sift.index (!(b ^^ true)))=pack ⟨b,false⟩ by
    cases b <;> rfl] at p
  exact ⟨p,f⟩

end Rule30.LampStop.Bank.Sift
