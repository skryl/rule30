import Rule30.TrackLyricWestProbeTapsScanner

/-! The third physical sweep writes one comparison bit per tap.
Its upper carry returns on the fourth sweep and remains at the
origin. This fills the entire data interface to the match meter. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 1600

def writer (p : CTS.Program) (a g : Signal) :=
  push (fun t => ((search p a g t 0).1.card.getD (⟨0,p.positive⟩,false),flush p))
    (fun t x q => if (array t x).tap then (q.1,write q.1 (paint p a g t x) q.2) else q)
def cache (p : CTS.Program) (a g : Signal) : Cache := fun t x =>
  (lock (fun u => east (returnAt a g) u x) (fun u => output (writer p a g u x).2) t,
    stop a t x)
def overflow (p : CTS.Program) (a g : Signal) (t x : Nat) :=
  let v := writer p a g t x
  write v.1 (paint p a g t x) v.2
def highWire (p : CTS.Program) (a g : Signal) :=
  pull (stop a) (overflow p a g) (fun _ _ z => z)
def tail (p : CTS.Program) (a g : Signal) :=
  lock (returnAt a (returnAt a g)) (fun t => highWire p a g t 0)

variable {a g : Signal} {p : CTS.Program} {s m t i : Nat}
  (e : final a (2^(m+1))) (h : final g s) (l : 2^(m+1)≤s) (y : Visit p s m)

include e h l y

theorem writerAt (b : i≤m) :
    writer p a g (s+2*site m+site i) (site i)=(y.card,buffer y.card s m i) := by
  unfold writer
  apply out _ _ (fun j => (y.card,buffer y.card s m j)) _ _ _ b
  · rw [learned e h l y];rfl
  · intro j c
    have u := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt c)
    have v := y.late
    have k := mono (Nat.le_of_lt c)
    have r : (array (s+2*site m+site j) (site j)).tap=true := by
      rw [exposed (by omega)];rfl
    rw [if_pos r,painted p e h l (Nat.le_of_lt c) (by omega)]
    rfl
  intro j x _ z w q
  rw [transparent z w (Nat.le_add_left ..),if_neg (by decide)]

theorem storedAt : stored (cache p a g) m y.delta (s+2*site m) := by
  intro t x u z
  refine ⟨endGate e (by omega),?_⟩
  intro j b
  subst x
  have n := ordered.mp u
  rw [cache,hold (forwardPulse (returnPulse e h l) _) _ z]
  dsimp only
  rw [writerAt e h l y n]
  exact outputs y n

theorem tailAt (b : s+4*site m≤t) :
    tail p a g t=buffer y.card s m (m+1) := by
  have r := returnPulse e (returnPulse e h l) (by omega)
  rw [tail,hold r _ (by omega)]
  let T := s+2*site m+2*site m
  have u := fromRight (T:=T) e (by unfold T;omega) (Nat.zero_le _) (overflow p a g)
  rw [Nat.sub_zero] at u
  change highWire p a g T 0=_
  rw [highWire,u,show T-site m=s+2*site m+site m by unfold T;omega,
    overflow,writerAt e h l y (Nat.le_refl _),painted p e h l (Nat.le_refl _) (by omega)]
  rfl

theorem readyAfter (b : s+4*site m≤4*2^(m+1)) (u : Nat) (last : Bool) :
    let v := cache p a g
    let j := ordinal (tail p a g (4*2^(m+1)+u)) last
    report (limit p) (readings v m) u j=true ↔
      4*2^(m+1)+u=(4+j.val)*2^(m+1)+y.delta%2^(m+1) :=
  timed (storedAt e h l y) (by have := y.late;omega) (by omega) _ _

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
