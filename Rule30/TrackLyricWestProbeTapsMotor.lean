import Rule30.TrackLyricWestProbeTapsLine

/-! Only the origin stores the arming phase, meter and upper
quotient. All three ranges are finite constants of the program. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1650000
set_option maxRecDepth 1800

structure Drive (p : CTS.Program) where
  tiles : Line p
  mode : Arm
  fuel : Fin (limit p+1)
  high : Buffer p

variable {p : CTS.Program} {c : Hand} {g : Signal}

def boot (d : Line p) : Drive p := ⟨reset d,.waiting,⟨0,Nat.succ_pos _⟩,flush p⟩
def spin (u : Drive p) (w : Pair) (z : Bool) : Drive p :=
  let d := step u.tiles w.1 z
  let a := trigger w u.mode
  let n := if u.mode=.active then bump u.fuel (u.tiles 0).lane.store.same
    else ⟨0,Nat.succ_pos _⟩
  let h := if (d 0).lane.store.delivered then (d 0).lane.store.high else u.high
  ⟨d,a,n,h⟩
def emit (u : Drive p) (last : Bool) :=
  u.mode == .active && (u.tiles 0).lane.store.same &&
    decide (u.fuel.val=(ordinal u.high last).val)
def running (d : Line p) (c : Hand) (g : Signal) : Nat → Drive p
  | 0 => boot d
  | t+1 => spin (running d c g t) (c (t+1)) (g (t+1))

theorem initHigh (p : CTS.Program) (a : Signal) (h : g 0=false) :
    tail p a g 0=flush p := by
  rw [tail,lock]
  exact congrArg Store.high (initStore p h a 0)

theorem behavior (d : Line p) (e : pilot c 0=false) (h : g 0=false) (t : Nat) :
    running d c g t=⟨live d (pilot c) g t,stage c t,counting p c g t,tail p (pilot c) g t⟩ := by
  induction t with
  | zero => rw [initHigh p _ h];rfl
  | succ t ih =>
    rw [running,ih,spin]
    dsimp only
    have k : step (live d (pilot c) g t) (c (t+1)).1 (g (t+1))=live d (pilot c) g (t+1) :=
      rfl
    rw [k,boundary d e h,boundary d e h]
    rfl

theorem outputs (d : Line p) (e : pilot c 0=false) (h : g 0=false) (t : Nat) (last : Bool) :
    emit (running d c g t) last=pulse p c g t last := by
  rw [emit,behavior d e h]
  dsimp only
  rw [boundary d e h]
  rfl

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
