import Rule30.DoubleTapePentPrime
import Rule30.DoubleTapePentFrontReceiver

/-!
Two six-command receivers with the same timing. The bit in position
18 of the leading word comes from the just-computed arithmetic result.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Prime
open Two.Feedback Control Routing.Op Rule30.Packet
set_option Elab.async false

def code (d w : Bool) := (if d then 55140 else 109573)+262144*w.toNat
def tail (d : Bool) := if d then [322553,140453,140453,140453,140453]
  else [117591,280020,140453,140453,140453]

def reader (d : Bool) : Front.Receiver where
  code := code d
  rest := tail d
  protect := by cases d <;> constructor <;> decide +kernel
  safe := by decide +revert +kernel
  agree := by decide +revert +kernel
  high := by decide +revert +kernel

private def plan (d w : Bool) (q : Reg) : Dense.Steps := [
  [(7,"13333"),(7,"13333"),(8,"31333"),(6,"31333"),(6,"33331"),(9,"31333")],
  [(11,"33331"),(9,"13333"),(9,"13333"),(8,"13333"),(8,"13333"),(10,"31333")],
  [(5,"33133"),(8,"31333"),(9,"31333"),(8,"13333"),(8,"13333"),(10,"31333")],
  [(12,"13333"),(11,"33331"),(12,"13333"),(10,"13333"),(12,"13333"),(12,"33133")],
  [(10,"13333"),(7,"13333"),(9,"33133"),(8,"13333"),(8,"13333"),(8,"13333")],
  [(12,"13333"),(12,"33133"),(13,"13333"),(13,"31333"),(14,"13333"),(14,"13333")],
  [(6,"13333"),(5,"33133"),(6,"31333"),(6,"13333"),(6,"33331"),(9,"31333")],
  [(11,"13333"),(9,"13333"),(9,"13333"),(8,"13333"),(8,"13333"),(10,"31333")],
  [(10,"13333"),(8,"13333"),(8,"13333"),(10,"31333"),(10,"33313"),(12,"13333")],
  [(9,"13333"),(10,"13333"),(11,"33331"),(11,"33313"),(10,"13333"),(12,"13333")],
  [(8,"13333"),(8,"13333"),(8,"13333"),(10,"31333"),(10,"33313"),(12,"13333")],
  [(12,"13333"),(15,"31333"),(16,"33331"),(19,"13333"),(21,"13333"),(20,"31333")],
  [(12,"13333"),(11,"1313311"),(13,"31333"),(13,"31333"),(15,"33313"),(18,"31333")],
  [(12,"13333"),(15,"31333"),(15,"13333"),(15,"13333"),(16,"13333"),(18,"13333")],
  [(6,"13333"),(7,"13333"),(9,"13333"),(8,"13333"),(8,"13333"),(10,"31333")],
  [(13,"13333"),(15,"13333"),(15,"31333"),(15,"13333"),(18,"31333"),(19,"13333")]][8*d.toNat+4*w.toNat+index q]!

set_option maxHeartbeats 2000000 in
private theorem checked (d w : Bool) (q : Reg) :
    Five.check (packet (update d w q)) ((reader d).codes w) (plan d w q)
      (Front.size 0 (packet q)) (Front.upper 0 (packet q))=true := by
  rcases q with ⟨a,b⟩
  decide +revert +kernel

def gap (k : Nat) := Front.distance k 0
def ticks (k : Nat) := 92+gap k
def cells (k : Nat) := 134+2*gap k
def drift (k : Nat) := 42+gap k
def cost (k : Nat) := ticks k+10*drift k
def stroke (k : Nat) (x : Row) := Five.Guarded.after x (ticks k) (cells k)
def stored (x : Row) := x 2 || x 7
def carry (x : Row) := x 5 ^^ stored x
def inputBit (k : Nat) (x : Row) := !(Recurrent.frame x 1 (-2-2*(gap k:Int)))
def outputBit (k : Nat) (x : Row) := (Front.Receiver.cell k).written x (-1)

variable {k n : Nat} {x y : Row} {q : Reg} {d b : Bool}

theorem lengths (k : Nat) : cells k=ticks k+drift k ∧ cost k=556+44*k := by
  change 134+2*(4+4*k)=92+(4+4*k)+(42+(4+4*k)) ∧
    92+(4+4*k)+10*(42+(4+4*k))=556+44*k
  omega

theorem registers (a : Five.Held x y (packet q)) : stored x=q.1 ∧ carry x=q.2 := by
  have p : (Five.packet (packet q)).testBit 2=x 2 := a.data 2 (by decide)
  have r : (Five.packet (packet q)).testBit 5=x 5 := a.data 5 (by decide)
  have z : (Five.packet (packet q)).testBit 7=x 7 := a.data 7 (by decide)
  unfold carry stored
  rw [←p,←r,←z]
  clear p r z a
  rcases q with ⟨v,w⟩
  decide +revert +kernel

theorem count (d b : Bool) : ((reader d).codes b).length=6 := by cases d <;> rfl

theorem preserve (d b : Bool) (k : Nat) (e : Pins x n y) :
    Pins ((reader d).make k b x) (cells k+n) ((reader d).make k b y) := by
  have h := (reader d).preserve k b e
  rw [count,show 20+2*Front.distance k 0+19*6+n=cells k+n by unfold cells gap;omega] at h
  exact h

def Ready (k : Nat) (d b : Bool) (x y : Row) (q : Reg) :=
  Five.Held x ((reader d).make k (!b) y) (packet q)

theorem Ready.pins (a : Ready k d b x y q) :
    inputBit k x=b ∧ outputBit k x=digit b q := by
  unfold Ready at a
  exact ⟨congrArg Bool.not (Front.Receiver.spacing a).1 |>.trans (Bool.not_not _),
    (Front.Receiver.pin a).trans (step d b q).1⟩

theorem stroke_eq (k : Nat) (x : Row) :
    Recurrent.frame ((Front.Receiver.cell k).written x) 6=stroke k x := by
  rw [Front.Cell.written_eq,Three.Cards.recurrent_after,Five.Guarded.after_after,stroke]
  change Five.Guarded.after x (14+gap k+13*6) (20+2*gap k+19*6)=_
  rw [show 14+gap k+13*6=ticks k by unfold ticks;omega,
    show 20+2*gap k+19*6=cells k by unfold cells;omega]

theorem Ready.receive (a : Ready k d b x y q) :
    Five.Held (stroke k x) y (packet (next d b q)) := by
  have h := Front.Receiver.accept (z:=(Front.Receiver.cell k).written x) a (fun _ _ _ => rfl)
    a.pins.2 (checked d (digit b q) q)
  rw [count,stroke_eq] at h
  exact h

theorem Ready.switched (a : Ready k d b x y q) :
    Five.Held (Recurrent.frame ((Front.Receiver.cell k).edit x) 6) y (packet (next d (!b) q)) := by
  have e : (Front.Receiver.cell k).edit x (-1)=digit (!b) q := by
    rw [Front.Cell.edit,Recurrent.toggle,if_pos rfl,(step d b q).2.1]
    exact congrArg Bool.not a.pins.2
  have h := Front.Receiver.accept (z:=(Front.Receiver.cell k).edit x) a (fun _ _ h => if_neg h) e
    (checked d (digit (!b) q) q)
  rw [count] at h
  exact h

theorem Ready.feedback (a : Ready k true b x y q) :
    stored (stroke k x)=outputBit k x ∧
    stored (Recurrent.frame ((Front.Receiver.cell k).edit x) 6)=(!outputBit k x) := by
  rw [(registers a.receive).1,(registers a.switched).1,a.pins.2]
  exact ⟨rfl,(step true b q).2.1⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Prime
