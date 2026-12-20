import Rule30.LampStopBorrowToggleContactOctetFieldRollNextGap

/-!
After a handoff the first marker is impossible throughout
every active command and thereafter on the permanent western
boundary. Thus only a genuine READ can trigger the detector.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll.After
open Rule30.LampStop.Borrow.Toggle
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

open Rule30.LampStop.Borrow

variable {v x : Row} {w : List Write.Op} {s : Bool} {f : Write.Input}

theorem shiftedRun (v : Row) (t : Nat) :
    Rule30.run (shift v 80) t=shift (Rule30.run v t) 80 := by
  rw [transport]
  funext i
  rw [shift,shift,frame,show i+(80-↑t)+↑t=i+80 by omega]

private theorem words (h : Toggle.Fits x (Write.load f s))
    (n t : Nat) (l : t<24) : ¬Has (Rule30.run x (24*n+t)) (-19) 7 0x68 := by
  intro e
  rw [run_add] at e
  have b : HiddenTile.Strip (Rule30.run (Rule30.run x (24*n)) 24) (-23) 24
      (Write.record f s (n+1)).bits := by
    rw [←run_add,←Nat.mul_succ]
    exact Write.read h _
  apply Bool.false_ne_true
  rw [←forbidden f s n t l,core,List.all_eq_true]
  intro i a
  have g := List.mem_range.mp a
  apply beq_iff_eq.mpr
  rw [←Watch.read (Write.legal f s n) (Write.read h n) b l g]
  exact (e _ g).symm

theorem excludes (h : Toggle.Fits x (Write.load f s)) (t : Nat) :
    ¬Has (Rule30.run x t) (-19) 7 0x68 := by
  have g := words h (t/24) (t%24) (by omega)
  rwa [Nat.div_add_mod] at g

private theorem covered (h : Toggle.Fits x (Write.Finite.install w s)) (t : Nat) :
    ¬(Rule30.run x t (-36)=false ∧ Has (Rule30.run x t) (-19) 7 0x68) := by
  rintro ⟨z,a⟩
  by_cases u : 288*w.length≤t
  · have p : HiddenTile.Restart.Past (Rule30.run x (288*w.length)) (-23) := by
      intro i l
      rw [show 288*w.length=24*(12*w.length) by omega,
        Write.Finite.reaches h _ (Nat.le_refl _) _ (by omega),
        face,if_pos l,Nat.sub_self,Closed.strip,Closed.rest]
    have b := Closed.permanent p (t-288*w.length) (-36) (by decide)
    rw [←run_add,Nat.add_sub_of_le u,z] at b
    contradiction
  apply excludes (Write.Finite.fits x w s) t
  intro i l
  rw [a _ l,Write.Finite.agree h (by omega)]

private theorem unpack {t : Nat} (h : gate (Rule30.run v t)) :
    Rule30.run (shift v 80) t (-36)=false ∧ Has (Rule30.run (shift v 80) t) (-19) 7 0x68 := by
  rw [shiftedRun]
  refine ⟨h.2.1,?_⟩
  intro i l
  rw [shift,show (-19:Int)+↑i+80=61+↑i by omega]
  exact h.2.2.1 i l

theorem finiteAlarm (h : Toggle.Fits (shift v 80) (Write.Finite.install w s)) (t : Nat) :
    alarm (Rule30.run v t) ↔
      ∃n,∃l : n<w.length,t=288*n+96 ∧ w[n]=.read ∧ Rule30.run v (288*n) 61=true := by
  rw [alarm,or_iff_right (fun g=>covered h t (unpack g)),watch,←shiftedRun,Write.Finite.exact_time h]
  simp only [shiftedRun,shift,show (-19:Int)+80=61 by decide]

theorem streamAlarm {g : Write.Script}
    (h : Toggle.Fits (shift v 80) (Write.load (Write.compile g) s)) (t : Nat) :
    alarm (Rule30.run v t) ↔ ∃n,t=288*n+96 ∧ g n=.read ∧ Write.state g s n=true := by
  rw [alarm,or_iff_right (fun a=>excludes h t (unpack a).2),watch,←shiftedRun,Write.exact_time h]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll.After
