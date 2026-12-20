import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderJoint

/-!
Use the first register for the current sum digit. It selects the next
sum via a command depending only on the adjacent operand pairs. The
second register accumulates whether any sum digit was nonzero. This
includes the final carry in the test.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint
open Commands (Op)
set_option maxRecDepth 5200
set_option maxHeartbeats 2300000

def now : Word → Bool → Bool
  | [],c => c
  | p::_,c => plus p c
def select (p : Digit) (w : Word) : Map := (now w (update p false),now w (update p true))
def flush := word (false,false)
def start (v : Word) := word (now v false,now v false)
def compute : Word → List Op
  | [] => flush
  | p::w => word (select p w) ++ compute w
def score (x : Row) (t : Nat) : Nat → Nat
  | 0 => (result x t).toNat
  | n+1 => (result x t).toNat+2*score x (t+6) n
def total (v : Word) (c : Bool) := first v+second v+c.toNat

variable {x : Row} {l : List Op} {t : Nat} {v w : Word} {p : Digit} {b h c : Bool}

theorem command (p : Digit) (w : Word) (c : Bool) :
    atBit (select p w) (plus p c)=now w (carry p c) := by
  rw [←(logic p c).1]
  cases plus p c <;> rfl

theorem arithmetic (p : Digit) (w : Word) (c : Bool) :
    total (p::w) c=(plus p c).toNat+2*total w (carry p c) := by
  have a := (Adder.table p c).2.2.2
  simp only [total,first,second,number]
  omega

theorem nonzero (b : Bool) (u : Nat) :
    decide (b.toNat+2*u≠0)=(b || decide (u≠0)) := by
  apply Bool.eq_iff_iff.mpr
  cases b <;> simp <;> omega

theorem length (w : Word) : (compute w).length=6*w.length+6 := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [compute,List.length_append,(table _ false false).1,ih,List.length_cons]
    omega

theorem Slot.scan (g : Slot x t (compute w++l) (entry (now w c) h)) :
    score x t w.length=total w c ∧
    Slot x (t+6*w.length+6) l (entry false (h || decide (total w c≠0))) := by
  induction w generalizing t c h with
  | nil =>
    have a := Slot.exec (f:=(false,false)) g
    refine ⟨?_,?_⟩
    · rw [List.length_nil,score,g.raw.1]
      simp [total,first,second,number,now]
    cases c <;> exact a
  | cons p w ih =>
    rw [compute,List.append_assoc,now] at g
    have f := g.exec
    rw [command] at f
    obtain ⟨a,d⟩ := ih f
    rw [List.length_cons,score,g.raw.1,a,arithmetic,nonzero,←Bool.or_assoc,
      show t+6*(w.length+1)+6=t+6+6*w.length+6 by omega]
    exact ⟨rfl,d⟩

theorem Slot.launch (g : Slot x t (start w++(compute w++l)) (entry false false)) :
    score x (t+6) w.length=first w+second w ∧
    Slot x (t+6*w.length+12) l (entry false (decide (first w+second w≠0))) := by
  have a := Slot.exec (f:=(now w false,now w false)) g
  change Slot x (t+6) (compute w++l) (entry (now w false) false) at a
  have f := a.scan
  rw [show t+6+6*w.length+6=t+6*w.length+12 by omega] at f
  simpa [total] using f

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint
