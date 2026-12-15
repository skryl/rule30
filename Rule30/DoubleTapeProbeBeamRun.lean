import Rule30.DoubleTapeProbeBeamAct

/-! The entire positive run, with one detector constrained to a
causal path. All samples come from the same unedited seed. The
observer and the visit timing are still external. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Beam
open Sweep
set_option Elab.async false

variable {Q : Type}

def beginAt (c : Two.Config Q) : Sensor Q :=
  ⟨showWatch (Duo.encode c),0,⟨Pass.beginAt c%16,by omega⟩⟩

def operate (p : Q → Two.Instr Q) (c : Two.Config Q) : Nat → Sensor Q × Nat
  | 0 => (beginAt c,Pass.beginAt c)
  | n+1 =>
    let (s,t) := operate p c n
    let r := dispatch s t (p s.state.pc)
    (r.1,t+r.2)

def observer (p : Q → Two.Instr Q) (c : Two.Config Q) (n : Nat) := (operate p c n).1
def date (p : Q → Two.Instr Q) (c : Two.Config Q) (n : Nat) := (operate p c n).2

theorem observer.next (p : Q → Two.Instr Q) (c : Two.Config Q) (n : Nat) :
    let s := observer p c n
    let t := date p c n
    observer p c (n+1)=(dispatch s t (p s.state.pc)).1 ∧
      date p c (n+1)=t+(dispatch s t (p s.state.pc)).2 := ⟨rfl,rfl⟩

theorem invariant (p : Q → Two.Instr Q) (c : Two.Config Q) (n : Nat) :
    Ready (observer p c n) (date p c n) (iterateSource (Two.step p) c n) (c.x+c.y+n) := by
  induction n with
  | zero => exact ⟨Within.ready c,rfl,Nat.zero_le _⟩
  | succ n ih =>
    rw [successor]
    exact ih.step p

theorem simulate (p : Q → Two.Instr Q) (c : Two.Config Q) (n : Nat) :
    let s := observer p c n
    let t := date p c n
    let v := iterateSource (Two.step p) c n
    let u := full s t
    Matches u v ∧
    (∀ j : Int, u.data.mem.cells j=run (init true).cells (256*t) (j+↑(256*t))) ∧
    (isXZero u.data=true ↔ v.x=0) ∧ (isYZero u.data=true ↔ v.y=0) ∧
    (p s.state.pc=.halt ↔ Two.stopped p v) := by
  have h := (invariant p c n).valid.spec
  refine ⟨h,fun _ => rfl,h.2.xzero,h.2.yzero,?_⟩
  change p (full (observer p c n) (date p c n)).pc=.halt ↔ _
  rw [h.1]
  rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Beam
