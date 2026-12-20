import Rule30.LampStopBorrowBellEighteenGuardPath

/-!
A pending pulse of any length controls an indefinite stationary
signal. Both the first opportunity and all later alarm sites are
independent of the value of the register.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Chime
open Ruler (frame)
open Packet (Has evolve agree)
open Weighted (chunk)
open Zero (Pending)
open Rule30.LampStop.Borrow.Bell
set_option Elab.async false
set_option maxRecDepth 9200
set_option maxHeartbeats 24000000

variable {x : Row} {j : Int} {n T t : Nat} {v : Bool}

def entry (x : Row) (j : Int) (T : Nat) :=
  Port.entry (line x j (length T)) Eighteen.launchPad (edge j T) (nominal T)

theorem before (h : Pending x j (T+wait n v) true) (a : 12∣T) (l : t<date T) :
    Quiet (frame (lane x (receiver (edge j T)) j T) t)
      (pos (edge j T) (nominal T) t) := by
  by_cases u : t+92≤nominal T
  · exact early h a _ u
  by_cases w : t<nominal T
  · have d : 96≤nominal T := by unfold nominal length;omega
    have g := approach h a (receiver (edge j T)) (k:=t-(nominal T-96)) (by omega)
    rw [show nominal T-96+(t-(nominal T-96))=t by omega,
        show edge j T+4-↑(t-(nominal T-96):Nat)=pos (edge j T) (nominal T) t by unfold pos;omega] at g
    exact g
  obtain ⟨p,q⟩ := launched (continued h a) (by unfold nominal;omega)
    (Port.target (edge j T) (receiver (edge j T)))
  have g := closing (j:=edge j T) p q (k:=t-nominal T) (by unfold date at l;omega)
  rw [←Ruler.add,show nominal T+(t-nominal T)=t by omega,
      show edge j T-92-↑(t-nominal T:Nat)=pos (edge j T) (nominal T) t by unfold pos;omega] at g
  exact g

theorem silent (h : Pending x j (T+wait n v) true) (a : 12∣T) (l : t<date T) :
    ¬ Fires (Rule30.run (entry x j T) t) := by
  intro f
  apply before h a l
  intro i r
  let z := lane x (receiver (edge j T)) j T
  let offset := edge j T-193-7+↑(date T)
  have p := congrFun (focus z offset t) (-36+↑i-↑t)
  change frame (view z offset) t (-36+↑i-↑t) = frame z t (offset+(-36+↑i-↑t)) at p
  rw [show offset+(-36+↑i-↑t)=pos (edge j T) (nominal T) t+↑i by
    unfold offset pos date;omega,frame,Int.sub_add_cancel] at p
  exact (f.2 i r).trans p

theorem delivered (h : Pending x j (T+wait n v) true) (a : 12∣T) :
    Eighteen.Fits (Rule30.run (entry x j T) (date T+21))
      (Eighteen.board (decide (n=0) && !v)) := by
  obtain ⟨p,q⟩ := Port.joined (continued h a) (by unfold nominal;omega) Eighteen.launchPad
  rw [run_add]
  exact Eighteen.enter p q

theorem alarm (h : Pending x j (T+wait n v) true) (a : 12∣T) (t : Nat) :
    Fires (Rule30.run (entry x j T) t) ↔
      (∃m : Nat,t=date T+21+18*m) ∧ n=0 ∧ v=false := by
  by_cases l : t<date T
  · constructor
    · exact fun z=>False.elim (silent h a l z)
    rintro ⟨⟨m,e⟩,_⟩
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show date T≤t by omega)
  obtain ⟨p,q⟩ := Port.joined (continued h a) (by unfold nominal;omega) Eighteen.launchPad
  rw [run_add]
  refine (onTime p q r).trans ?_
  simp [Nat.add_assoc]

theorem west (h : Pending x j (T+wait n v) true) (a : 12∣T) :
    LampStop.Borrow.Bell.Carrier.Alike (entry x j T)
      (Eighteen.exterior (Eighteen.phase (date T+21))) (Eighteen.radius (date T+21)) :=
  Eighteen.uniform (delivered h a)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Chime
