import Rule30.DrumPitchLogicRouting
import Rule30.DrumPitchLogicLine

/-! Comparison with Pitch. The comparison orbit is used only in the
proof. Neither its cells nor its tap mask occur in the return law. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Selector
open Penta
open Triad (Token)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

variable {Q : Type}

def controls (p : Counter.Program Q) (c : Pitch.Code Q) (d : Token Q) : Plan := fun j =>
  let v := Pitch.letter c d j
  ⟨Triad.alert p v, query p c v, Triad.toggle p v⟩

def count (c : Pitch.Code Q) := Pitch.width c.size-6
def initial (c : Pitch.Code Q) (s : Two.Config Q) (j : Nat) :=
  (Pitch.start c s)[j]?.join.isSome

theorem length (c : Pitch.Code Q) : count c+6=Pitch.width c.size := by
  have := c.large
  unfold count Pitch.width
  omega

theorem stock (p : Counter.Program Q) (c : Pitch.Code Q) (d : Token Q) :
    Rotor.Front.Pulse.eventuallyRepeats (seed (controls p c d) (count c)) := by
  apply periodic _ _ c.size (Nat.zero_lt_of_lt c.large)
  intro j
  simp only [controls,Pitch.phaseLetter]

def machine (p : Counter.Program Q) (c : Pitch.Code Q) (d : Token Q) (s : Two.Config Q) :=
  play (controls p c d) (count c) (Pitch.start c s).length (Pitch.nonempty c s) (initial c s)

def shadow (p : Counter.Program Q) (c : Pitch.Code Q) (d : Token Q) (f : Stream) : Nat → Row
  | 0 => Pitch.seed p c d
  | j+1 => Pitch.next c.size (shadow p c d f j) (f j).2

def points (p : Counter.Program Q) (c : Pitch.Code Q) (d : Token Q) (f : Stream) :
    Pitch.Points := fun j => (shadow p c d f j,(f j).2)

theorem alignedAt (p : Counter.Program Q) (c : Pitch.Code Q) (d : Token Q) (f : Stream)
    (j : Nat) : Two.Feedback.Five.Held (points p c d f j).1
      ((Pitch.supply p c d).stock j) (Tern.phase (phase (controls p c d) f j)) := by
  induction j with
  | zero => exact Pitch.loaded p c d
  | succ j ih =>
    have r := Pitch.prepare (f:=points p c d f) (j:=j) ih
    exact (Pitch.slot c.large r (f j).2).2.1

variable {p : Counter.Program Q} {c : Pitch.Code Q} {d : Token Q} {s : Two.Config Q}
    {f : Stream}

def Running (p : Counter.Program Q) (c : Pitch.Code Q) (d : Token Q) (s : Two.Config Q)
    (f : Stream) := Line (controls p c d) (count c) (Pitch.start c s).length (initial c s) f

theorem routed (g : Running p c d s f) (j k : Nat) (l : k<Pitch.width c.size) :
    data f j k=true ↔ Pitch.high p c d (points p c d f) j k := by
  have r := Pitch.prepare (f:=points p c d f) (j:=j) (alignedAt p c d f j)
  have z := (Line.lamps g j k (by rw [length]; exact l)).2
  rw [z,Pitch.high,Pitch.sends c r]
  change test _ (sampleAt (query p c (Pitch.letter c d j)) (Pitch.width c.size-6) k)=true ↔ _
  rw [unmasked,(by decide : ∀b r,front (mk b r)=b),(by decide : ∀b r,rear (mk b r)=r)]
  rfl

theorem wired (g : Running p c d s f) :
    Pitch.Wired p c d s (Pitch.supply p c d) (points p c d f) := by
  refine ⟨Pitch.loaded p c d,?_,fun _ => rfl,?_⟩
  · intro j l
    change (f j).2=true ↔ _
    rw [Line.prefixBits g j l,initial]
    cases (Pitch.start c s)[j]? with
    | none => simp
    | some a => cases a <;> simp
  intro j k l
  have t := Line.copy g j k (by rw [length]; exact l)
  rw [length] at t
  change (f _).2=true ↔ _
  rw [t]
  exact routed g j k l

theorem reports (g : Running p c d s f) (j k : Nat) (l : k<Pitch.width c.size) :
    alarm f j k=(decide (k=0) && Pitch.flag p c d (points p c d f) j) := by
  have r := Pitch.prepare (f:=points p c d f) (j:=j) (alignedAt p c d f j)
  rw [(Line.lamps g j k (by rw [length]; exact l)).1,Pitch.flag,Pitch.choice c.large r]
  have h : ∀a b r,report a (mk b r)=(a && (b && decide (r=false))) := by decide
  rw [h]
  rfl

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Selector
