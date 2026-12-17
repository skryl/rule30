import Rule30.TrackLyricWestProbeSkiff

/-! A single scalar register. It counts down through the last raw
input and then up until a unique physical echo permits a fresh wait.
The bit in the return mode records the passage of completion. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ferry
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1500

inductive Phase where
  | down (remaining : Nat)
  | up (age : Nat) (ready : Bool)
inductive State where
  | idle (remaining : Nat) (bank : Chain)
  | active (phase : Phase) (bank : Chain)
  | off

def number : Phase → Nat
  | .down d => d
  | .up a _ => a
def ready : Phase → Bool
  | .down _ => false
  | .up _ r => r
def take (z : Pair) : Phase → Packet
  | .down q => packet q z
  | .up .. => none
def shift (done : Bool) : Phase → Phase
  | .down q => if q=1 then .up 0 done else .down (q-1)
  | .up a r => .up (a+1) (r || done)

def load (q : Nat) (b : Chain) : State :=
  if armed q then .active (.down q) (startAt b) else .idle q b
def advance (p : CTS.Program) (z : Pair) : State → State
  | .off => .off
  | .idle q b => load (q-1) (move none b)
  | .active m b =>
    let y := move (take z m) b
    let c := (y 0).core.now
    let a := shift (c.echo .done) m
    if lit c then .off
    else if ready m && (y 0).live then load (wait p (number a/3)-number a) y
    else .active a y

def process (p : CTS.Program) (f : Nat → Pair) (b : Chain) (N : Nat) : Nat → State
  | 0 => load (startDelay p N) b
  | t+1 => if t<beginTime p N then process p f b N t
    else advance p (f (t+1)) (process p f b N t)
def ring (p : CTS.Program) (f : Nat → Pair) (b : Chain) (N t : Nat) :=
  0<t ∧ process p f b N (t-1)≠.off ∧ process p f b N t=.off
def phase (D u : Nat) : Phase :=
  if u<D then .down (D-u) else .up (u-D) (decide (D+lag D≤u))
def state (v : Chain) (f : Nat → Pair) (D u : Nat) :=
  State.active (phase D u) (flow v f D u)
def response (p : CTS.Program) (v : Chain) (f : Nat → Pair) (D u : Nat) :=
  if test f D u then State.off
  else if decide (D+lag D<u) && slow f D 0 u then
    load (wait p ((u-D)/3)-(u-D)) (flow v f D u)
  else state v f D u

variable {D u : Nat} (f : Nat → Pair)

theorem gate (D u : Nat) : ready (phase D u)=decide (D+lag D<u+1) := by
  rw [phase]
  split
  · rw [decide_eq_false (by omega)];rfl
  simp [ready];omega

theorem value (l : D≤u) : number (phase D u)=u-D := by
  rw [phase,if_neg (by omega)];rfl

theorem admitted (D u : Nat) : take (f u) (phase D u)=source f D (u+1) := by
  rw [phase]
  split
  · exact packetAt ..
  rw [source,if_neg (by omega)];rfl

theorem motion (u : Nat) (d : 0<D) :
    shift (port .done f D (u+1)) (phase D u)=phase D (u+1) := by
  have e : port .done f D (u+1)=decide (u+1=D+lag D) := by
    apply Bool.eq_iff_iff.mpr
    rw [done f d,decide_eq_true_eq];rfl
  rw [e,phase,phase]
  by_cases a : u+1<D
  · rw [if_pos a,if_pos (by omega),shift,if_neg (by omega),show D-u-1=D-(u+1) by omega]
  rw [if_neg a]
  by_cases h : u<D
  · rw [if_pos h,shift,if_pos (by omega),show u+1-D=0 by omega]
    simp only [Phase.up.injEq,true_and]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq];omega
  rw [if_neg h,shift,show u-D+1=u+1-D by omega]
  simp only [Phase.up.injEq,true_and]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem stepAt (p : CTS.Program) (v : Chain) (u : Nat) (d : 0<D) :
    advance p (f u) (state v f D u)=response p v f D (u+1) := by
  rw [state,advance,admitted,←flow]
  have a := listen v f D (u+1)
  rw [a.1,a.2,gate]
  have e : (ideal f D 0 (u+1)).echo .done=port .done f D (u+1) := rfl
  rw [e,motion f _ d,response]
  by_cases h : D+lag D<u+1
  · rw [value (by omega)];rfl
  rw [decide_eq_false h,Bool.false_and];rfl

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ferry
