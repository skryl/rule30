import Rule30.TrackLyricWestProbeTapsLane

/-! Wipe stale timer state using one front at unit speed. Only
the origin gets an externally supplied reset. A new round can
begin with an arbitrary old line including arbitrary old flags. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1550000
set_option maxRecDepth 1600

structure Tile (p : CTS.Program) where
  hit : Bool
  lane : Lane p
abbrev Line (p : CTS.Program) := Nat → Tile p

variable {p : CTS.Program} {a g : Signal} {t x : Nat}

def reset (d : Line p) : Line p
  | 0 => ⟨true,seed p true⟩
  | x+1 => d (x+1)
def gate (base anchor slow : Bool) (l c r : Tile p) : Tile p :=
  let z := !base && l.hit
  let y := if z then seed p false else c.lane
  let w := if z || c.hit then seed p false else r.lane
  ⟨z,update base anchor slow l.lane y w⟩
def step (d : Line p) (anchor slow : Bool) : Line p :=
  fun x => gate (decide (x=0)) anchor slow (d (x-1)) (d x) (d (x+1))
def live (d : Line p) (a g : Signal) : Nat → Line p
  | 0 => reset d
  | t+1 => step (live d a g t) (a (t+1)) (g (t+1))

theorem interior (l c r : Tile p) (x y : Bool) :
    gate false x y l c r=gate false false false l c r := rfl

theorem clean (d : Line p) (e : a 0=false) (h : g 0=false) (l : x≤t) :
    live d a g t x=⟨decide (t=x),lane p a g t x⟩ := by
  induction t generalizing x with
  | zero =>
    obtain rfl : x=0 := by omega
    rw [initial p e h];rfl
  | succ t ih =>
    rw [live,step,gate,ih (x:=x-1) (by omega)]
    dsimp only
    rw [hitTime]
    by_cases r : t+1=x
    · rw [decide_eq_true r,Bool.true_or,if_pos rfl,if_pos rfl,←advance,
        before (x:=x) p e h (by omega),before (x:=x+1) p e h (by omega)]
    rw [ih (x:=x) (by omega)]
    dsimp only
    rw [decide_eq_false r,Bool.false_or,if_neg (by decide)]
    by_cases b : t=x
    · rw [decide_eq_true b,if_pos rfl,←advance,before (x:=x+1) p e h (by omega)]
    rw [decide_eq_false b,if_neg (by decide),ih (x:=x+1) (by omega)]
    dsimp only
    rw [advance]

theorem boundary (d : Line p) (e : a 0=false) (h : g 0=false) (t : Nat) :
    (live d a g t 0).lane=lane p a g t 0 := by rw [clean d e h (Nat.zero_le _)]

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
