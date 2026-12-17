import Rule30.TrackLyricWestProbeTapsMotor

/-! On starting fresh input the timer receives no more signals
from the old bank. The pending final-tag date is already latched. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track.Shape (table)
set_option Elab.async false
set_option maxHeartbeats 1650000
set_option maxRecDepth 1700

def clip {α : Type} (z : α) (S : Nat) (f : Nat → α) (t : Nat) :=
  if 0<t ∧ t≤S then f t else z
def driver {p : CTS.Program} (d : Line p) (b : Ferry.Chain) (f : Nat → Pair) (D S : Nat) :=
  running d (clip blank S (hand b f D)) (clip false S (survivor b f D))

variable {p : CTS.Program} {P w v : Word} {a : Bool} {t S k D : Nat}
  {c : Hand} {g : Signal}

theorem latched (l : t≤S) : stage (clip blank S c) t=stage c t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [stage,stage,ih (by omega),clip,if_pos ⟨Nat.succ_pos _,l⟩]

theorem sticky {M : Nat} (r : ∀t,stage c t=.active ↔ M≤t) (b : M≤S) (t : Nat) :
    stage (clip blank S c) t=.active ↔ M≤t := by
  by_cases l : t≤S
  · rw [latched l,r]
  have h : S≤t := by omega
  clear l
  induction h with
  | refl => rw [latched (Nat.le_refl _),r]
  | @step j m ih =>
    change S≤j at m
    rw [stage,(ih.mpr (by omega)),trigger]
    simp;omega

theorem retained (o : opening (table P) w k t) (i : 0<k) (l : large (table P) w k)
    (e : line (table P) w k=a::v) (d : Line (table P)) (b : Ferry.Chain)
    (z : 4*epoch (table P) w.length k≤S) (last : Bool) (u : Nat) :
    let p := table P
    let D := interval p w.length k
    let T := date p w k t
    emit (driver d b (feed (trace p w) T D) D S u) last=true ↔
      T+u=target p w (k+1) (t+period p*Queue.cost p (3*k) a v) last := by
  let p := table P
  let D := interval p w.length k
  let T := date p w k t
  let f := feed (trace p w) T D
  have q : 0<epoch p w.length k := by rw [span];have := Nat.two_pow_pos (depth p w.length k);omega
  obtain ⟨y,j⟩ := travelBound o i l
  have x : final (pilot (clip blank S (hand b f D))) (epoch p w.length k) := by
    intro n r
    by_cases h : n≤S
    · rw [pilot,clip,if_pos ⟨by omega,h⟩]
      exact anchored b f p w.length k _ r
    rw [pilot,clip,if_neg (by omega)]
    simp [blank];unfold p at *;omega
  have m : final (clip false S (survivor b f D)) (ageAt p w k t) := by
    intro n r
    unfold p at q r
    by_cases h : n≤S
    · rw [clip,if_pos ⟨by omega,h⟩]
      exact arrived b o i l _ r
    rw [clip,if_neg (by omega)]
    simp;unfold p;omega
  dsimp only [driver]
  rw [outputs _ rfl rfl]
  exact timing o i l e x m (sticky (armed b f p w.length k) z) last u

theorem beforeArm (d : Line p) (b : Ferry.Chain) (f : Nat → Pair) (N k : Nat)
    (h : t≤S) (u : t<4*epoch p N k) (last : Bool) :
    emit (driver d b f (interval p N k) S t) last=false := by
  rw [driver,outputs _ rfl rfl,pulse,latched h]
  have a := mt (armed b f p N k t).mp (Nat.not_le_of_lt u)
  simp [a]

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
