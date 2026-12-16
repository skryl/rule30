import Rule30.CompassBellApertureSevenSoundPortRivetOctaveTime

/-! Skip the original commands, take one generated bit every
eight ticks, and retain the accumulated value across the zero
deletions. The last operation consumes the generated singleton. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Octave
open Compass.Pulse (Word)

def holds (k : Nat) := List.replicate k Rail.hold
def frontOps (m : Nat) (w : Word) := holds (m+2) ++ w.map Rail.toggle
def pad (m : Nat) := holds (m+1)
def through (w : Word) := frontOps w.length w ++ pad w.length
def ops (w : Word) := through w ++ [Rail.toggle true]
def mount (w : Word) (x : Row) := Rail.install 0 (ops w) x

variable {x : Row} {w : Word} {m : Nat}

theorem hold (k : Nat) (r : Bool) : Rail.evaluate (holds k) r=r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [holds,List.replicate_succ,Rail.evaluate,show Rail.act Rail.hold r=r by cases r <;> rfl]
    exact ih

theorem frontOpsLength (m : Nat) (w : Word) : (frontOps m w).length=m+2+w.length := by
  simp [frontOps,holds]

theorem lengths (w : Word) :
    (through w).length=3*w.length+3 ∧ (ops w).length=length w.length ∧
    Rail.ticks (through w)=decideAt w.length ∧ Rail.ticks (ops w)=submit w.length := by
  simp only [through,ops,Rail.ticks,pad,frontOpsLength,List.length_append,List.length_cons,
    List.length_nil,holds,List.length_replicate,submit,decideAt,length]
  omega

theorem frontOpsData (m : Nat) (w : Word) : Rail.evaluate (frontOps m w) true=datum w := by
  rw [frontOps,Rail.append,hold,Rail.parity,datum];cases Rail.odd w <;> rfl

theorem delivered (w : Word) : Rail.evaluate (through w) true=datum w := by
  rw [through,pad,Rail.append,hold,frontOpsData]

theorem outcomeBit (w : Word) : Rail.evaluate (ops w) true=Rail.odd w := by
  rw [ops,Rail.append,delivered,Rail.evaluate,Rail.evaluate,Rail.command,datum]
  cases Rail.odd w <;> rfl

theorem held (g : x (origin w.length)=true) :
    Pin.Prepared (mount w x) (submit w.length) 0 ∧
    run (mount w x) (submit w.length) (Pin.site (submit w.length) 0)=Rail.odd w := by
  have z := Rail.loaded 0 (ops w) x
  unfold origin at g
  rw [(lengths w).2.2.2,Rail.answer,(lengths w).2.1,g,outcomeBit] at z
  exact z

theorem activation (g : x (origin w.length)=true) :
    Pin.Verdict (run (mount w x)) (submit w.length) 0 (Rail.odd w) := by
  rw [←(held g).2];exact (held g).1.follows.result

theorem compile (g : x (origin w.length)=true) :
    (Sound.alarmBit.eventually (mount w x) ↔ halt w) ∧
    ((∃i,Meter.Thirteen.alarm (run (mount w x)) i) ↔ halt w) := by
  rw [outcome];exact (activation g).exact

theorem late (g : x (origin w.length)=true) :
    let y:=run (mount w x) (decideAt w.length)
    let m:=target w.length
    y (m-2)=true ∧ y (m-1)=false ∧ y m=datum w ∧
    run y 1 (m-1)=Rail.odd w ∧ run y 8 (m-6)=Rail.odd w := by
  have e := Rail.test 0 (through w) [] (Rail.toggle true) x
  change x (Rail.origin (length w.length) 0)=true at g
  change let L:=(ops w).length
         let z:=run (mount w x) (Rail.ticks (through w))
         let b:=Rail.location L 0 (through w).length
         let r:=Rail.evaluate (through w) (x (Rail.origin L 0))
         Rail.read z b=Rail.toggle true ∧ z b=r ∧
           run z 1 (b-1)=Rail.act (Rail.toggle true) r ∧
           run z 8 (b-6)=Rail.act (Rail.toggle true) r at e
  dsimp only at e
  rw [(lengths w).2.1,(lengths w).2.2.1,(lengths w).1,g,delivered,
    show Rail.act (Rail.toggle true) (datum w)=Rail.odd w by
      rw [Rail.command,datum];cases Rail.odd w <;> rfl] at e
  exact ⟨congrArg Prod.fst e.1,congrArg Prod.snd e.1,e.2⟩

end Octave

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
