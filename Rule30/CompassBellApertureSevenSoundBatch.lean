import Rule30.CompassBellApertureSevenSoundRequest
import Rule30.CompassBellApertureSevenSoundVeto

/-! An unbounded number of generated passes, with the same final
tape. The observed time distinguishes the prefix and pass count
even at fixed input length. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Current
open Rotor.Front.Pair.Compass.Queue
open Flare
open SparseTag
open Fast (shape)

theorem irregular : ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular (fun w => alarmBit.eventually (code.row w)) :=
  inseparable [] 1 (by decide) (fun _ _ _ => Iff.rfl)

variable (xs : Bits) (n : Nat) (b : Bool)

theorem works :
    let w := Tide.raw xs n b
    let x := code.row w
    let q := clock xs n b
    let r := q.row (Tide.age xs n)
    let p := port xs n
    let t := Tide.time xs n
    x=q.x ∧ sim.Rel (CTS.initial prog w) x ∧ q.Loaded prog ∧
    (alarmBit.eventually x ↔ Reaches (CTS.initial prog w)) ∧
    (alarmBit.eventually x ↔ ∃i,q.RawReport (shape prog) 3 i 0) ∧
    q.tap (3*Tide.index xs.length n+1)+↑t=p ∧
    (run x t p=true ↔ q.Mark prog.size 3 r) ∧
    (Failed x ↔ q.Mark prog.size 3 r) ∧
    ∀j,if b=true then Break (view x j) (date xs n+1677*j) else Rings (view x j) := by
  refine ⟨encoded xs n b,initialized xs n b,loaded xs n b,(verdict xs n b).1,?_,
    positioned xs n b,?_,?_,precise xs n b⟩
  · rw [encoded];exact observed xs n b
  · rw [encoded];exact (occupied xs n b).1
  rw [encoded];exact (occupied xs n b).2

theorem pulses (j : Nat) :
    let x := view (code.row (Tide.raw xs n b)) j
    if b=true then Shell.Strike x (Tide.time xs n) j else Ongoing x := by
  rw [encoded]
  have h := Shell.across (entered xs n b) j
  rw [Nat.zero_add] at h
  cases b
  · exact Shell.ongoing h
  exact Shell.strike h

theorem downstream (j k : Nat) :
    let x := code.row (Tide.raw xs n true)
    let u := Shell.pulse (Tide.time xs n) j
    Rings (view (Tower.trial (run x u) (4-533*↑j) true) (j+k)) := by
  rw [encoded]
  have h := Shell.cascade (entered xs n true) j k
  rw [Nat.zero_add] at h
  exact h

def release (xs : Bits) (D d : Nat) := date (Tide.extend xs D d) (Tide.levels d)

variable (D d : Nat)

theorem batch (a : d≤D) :
    let N := Tide.batch xs.length D
    let w := Tide.word xs D d b
    let q := clock (Tide.extend xs D d) (Tide.levels d) b
    w.length=N ∧ Depth.rounds (Tide.levels d)=d ∧
    (b=true → q.RawReport (shape prog) 3 (Tide.date N d) 0 ∧
      (∀j<Tide.date N d,¬q.RawReport (shape prog) 3 j 0) ∧
      Focus.Path.state prog w (Tide.date N d)=atPhase 3 Tide.finalTape) ∧
    (if b=true then Break (code.row w) (release xs D d) else Rings (code.row w)) := by
  refine ⟨Tide.widthAt xs D d b a,Tide.depthCount d,?_,?_⟩
  · intro h
    subst b
    have f := earlier (Tide.extend xs D d) (Tide.levels d)
    dsimp only at f
    rw [Tide.dateEq xs D d a] at f
    exact ⟨f.1,f.2.1,Tide.finalState xs D d a⟩
  rw [Tide.word,encoded]
  cases b
  · exact Shell.silent (entered ..)
  exact Shell.broken (entered ..)

theorem distinct {ys : Bits} {k : Nat} (l : xs.length=ys.length) (h : d≤D) (a : k≤D)
    (u : release xs D d=release ys D k) : d=k ∧ xs=ys := by
  apply Tide.unique xs D d l h a
  left
  unfold release date Shell.date at u
  omega

end Rule30.Watched.Control.Seven.Edge.Sound.Current
