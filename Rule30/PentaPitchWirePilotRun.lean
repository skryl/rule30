import Rule30.PentaPitchWirePilotLine
import Rule30.PentaPitchMonitor

/-! Replace the distinguished lead on the entire return machine by
two raw first-word tests of one independent ordinary Rule 30 orbit. -/
namespace Rule30.Penta.Pitch.Wire.Pilot
set_option Elab.async false
set_option maxRecDepth 4096


open Triad (Token)
open Counter (Program)
open DoubleRelay.Bobbin

abbrev Board := Row × State
variable {Q : Type}

def boot (p : Program Q) (c : Code Q) (d : Token Q) (s : Two.Config Q) : Board :=
  let z := attach start (Train.installed (width c.size) (Pitch.start c s).length (input c s))
  (draw c (Pitch.seed p c d) z,z)

def tick (p : Program Q) (c : Code Q) (d : Token Q) (L : Nat) (a : Board) : Board :=
  let z := update L (scanner p c d) a.1 a.2
  (draw c (step a.1) z,z)

def loop (p : Program Q) (c : Code Q) (d : Token Q) (s : Two.Config Q) : Nat → Board
  | 0 => boot p c d s
  | t+1 => tick p c d (delay (width c.size) (Pitch.start c s).length) (loop p c d s t)

theorem markedLoop (p : Program Q) (c : Code Q) (d : Token Q) (s : Two.Config Q)
    (t : Nat) : (Pitch.loop p c d s t).2.first=Train.paint 0 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change Train.next (Pitch.loop p c d s t).2.first=Train.paint 0 (t+1)
    rw [ih,Train.moves]

theorem follows (p : Program Q) (c : Code Q) (d : Token Q) (s : Two.Config Q) (t : Nat) :
    let z := Pitch.loop p c d s t
    loop p c d s t=(z.1,attach (clock t) z.2) := by
  dsimp only
  induction t with
  | zero =>
    have e := markedLoop p c d s 0
    exact Prod.ext (driven e c (Pitch.seed p c d)) rfl
  | succ t ih =>
    rw [loop,ih]
    let L := delay (width c.size) (Pitch.start c s).length
    have a := through (markedLoop p c d s t) L (scanner p c d) (Pitch.loop p c d s t).1
    simp only [tick,a,L] at *
    exact Prod.ext (driven (markedLoop p c d s (t+1)) c (step (Pitch.loop p c d s t).1)) rfl

theorem physical (p : Program Q) (c : Code Q) (d : Token Q) (s : Two.Config Q)
    (t : Nat) : (loop p c d s t).2.pilot.row=run seed t := by
  rw [follows]
  exact pureRow t

def monitor (q : Two.CM.Table) (σ : Two.CM.State) (t : Nat) :=
  let s := Triad.instanceFor q σ
  let z := loop Universal.program fixed dummy s t
  Train.Coil.high (width fixed.size) (Pitch.start fixed s).length (view z.2)

theorem unchanged (q : Two.CM.Table) (σ : Two.CM.State) :
    monitor q σ=Pitch.monitor q σ := by
  funext t
  unfold monitor
  dsimp only
  rw [follows]
  rfl

theorem universal (q : Two.CM.Table) (σ : Two.CM.State) :
    (∃t,monitor q σ t=true) ↔ Two.CM.Terminates q σ := by
  rw [unchanged,Pitch.instantaneous]

theorem sustained (q : Two.CM.Table) (σ : Two.CM.State) :
    (∀n,∃t,n≤t ∧ monitor q σ t=true) ↔ Two.CM.Terminates q σ := by
  rw [unchanged,Pitch.sustained]

end Rule30.Penta.Pitch.Wire.Pilot
