import Rule30.BobbinRelayRailTwinStageCycle
import Rule30.BobbinRelayRailTwinStageRaceGuardUpdate

/-!
The instruction stream can consist of literal words. Every full pulse
leaves all of these words unchanged and returns the same carry profile.
The same law gives an explicit initial phase for a finite preload.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


namespace Stable

variable {x : Tape} {u : Trace} {w l : Nat} {q : Carry}

theorem compose (i j : Nat) :
    carry q x (i+j)=carry (carry q x i) (drop x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [←Nat.add_assoc,carry,carry,ih];rfl

theorem head (u : Trace) (n : Nat) :
    walk (q::u) x n=carry q x n :: walk u (send q x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,ih,cross,carry,walk];rfl

theorem after (t : Trace) (x : Tape) (n : Nat) :
    drop (Repeat.unscan t x) n=Repeat.unscan (walk t x n) (drop x n) := by
  induction t generalizing x with
  | nil =>
    have e : walk [] x n=[] := by
      induction n with
      | zero => rfl
      | succ n ih => rw [walk,ih];rfl
    rw [e];rfl
  | cons q t ih =>
    have e : drop (send q x) n=send (carry q x n) (drop x n) := by
      funext i
      rw [drop,send,send,Nat.add_assoc,compose]
    rw [Repeat.unscan,ih,head,Repeat.unscan,e]

theorem part (p : Steady pulse pulse w l) (r : Nat) :
    walk (pulse.take r) w.testBit l=pulse.take r := by
  have initialPart (t : Trace) (s : Tape) (i : Nat) :
      walk (t.take r) s i=(walk t s i).take r := by
    induction i with
    | zero => rfl
    | succ i ih => rw [walk,ih,Primed.cross_take,walk]
  rw [initialPart,p.1]

theorem unpack (e : walk u w.testBit l=u) (s : Tape) :
    Repeat.unscan u (Rec.concat w.testBit l s)=
    Rec.concat (Repeat.unscan u w.testBit) l (Repeat.unscan u s) := by
  have h : ∀i<l,Rec.concat w.testBit l s i=w.testBit i := fun i hi => if_pos hi
  funext i
  by_cases z : i<l
  · exact (Zero.Cycle.undo h u i z).trans (if_pos z).symm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : l≤i)
  change drop (Repeat.unscan u _) l j=_
  rw [after,cover h,e,Rec.tail,Rec.concat,if_neg (by omega),show l+j-l=j by omega]

theorem preserve (e : Steady pulse pulse w l) (s : Tape) :
    Repeat.unscan pulse (Rec.concat w.testBit l s)=
    Rec.concat w.testBit l (Repeat.unscan pulse s) := by
  rw [unpack e.1]
  have equal : ∀i<l,w.testBit i=fillTrace pulse w.testBit i :=
    fun i hi => (e.2 ⟨i,hi⟩).symm
  funext i
  rw [Rec.concat,Rec.concat]
  split
  · have g := Zero.Cycle.undo equal pulse i (by assumption)
    rw [Repeat.unpacked] at g
    exact g
  rfl

theorem guard (b : Bool) : Steady pulse pulse (bits b) 195 := by
  cases b <;> apply steady <;> decide +kernel

theorem base : Steady pulse pulse minusBits 713 := by
  apply steady <;> decide +kernel

def segment (b : Bool) (s : Tape) :=
  Rec.concat (bits b).testBit 195 (Rec.concat minus 713 s)

theorem segmentStable (b : Bool) (s : Tape) :
    Repeat.unscan pulse (segment b s)=segment b (Repeat.unscan pulse s) := by
  unfold segment minus
  rw [preserve (guard b),preserve base]

end Stable
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
