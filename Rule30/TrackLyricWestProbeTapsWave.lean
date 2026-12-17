import Rule30.TrackLyricWestProbeTapsRoad

/-! Timing pulses and local latches. Earlier activity can be
arbitrary. The last pulse outward and its reflection supply the
write enables for two sweeps. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
set_option Elab.async false
set_option maxHeartbeats 1550000
set_option maxRecDepth 1500

abbrev Signal := Nat → Bool
abbrev Wire := Nat → Nat → Bool

def final (g : Signal) (s : Nat) := ∀t,s≤t → (g t=true ↔ t=s)
def east (g : Signal) := push g (fun _ _ q => q)
def lock {α : Type} (g : Signal) (data : Nat → α) : Nat → α
  | 0 => data 0
  | t+1 => if g (t+1) then data (t+1) else lock g data t

def stop (anchor : Signal) (t x : Nat) :=
  lock (fun u => east anchor u x) (fun u => endBit (array u x)) t

def west (a g : Signal) := pull (stop a) (east g) (fun _ _ z => z)
def returnAt (a g : Signal) : Signal := fun t => west a g t 0

variable {α : Type} {a g : Signal} {t s x m T : Nat}

theorem hold (h : final g s) (d : Nat → α) (l : s≤t) : lock g d t=d s := by
  induction l with
  | refl =>
    cases s with
    | zero => rfl
    | succ s => rw [lock,if_pos ((h _ (Nat.le_refl _)).mpr rfl)]
  | @step j e ih =>
    change s≤j at e
    rw [lock,if_neg (mt (h _ (by omega)).mp (by omega)),ih]

theorem eastAt (g : Signal) (s x : Nat) : east g (s+x) x=g s := by
  induction x with
  | zero => rw [east,Nat.add_zero,push]
  | succ x ih => rw [east,←Nat.add_assoc,push];exact ih

theorem forwardPulse (h : final g s) (x : Nat) :
    final (fun t => east g t x) (s+x) := by
  intro t l
  have b := eastAt g (t-x) x
  rw [Nat.sub_add_cancel (by omega : x≤t)] at b
  dsimp only
  rw [b,h _ (by omega)]
  omega

theorem endGate (e : final a (2^(m+1))) (l : 2^(m+1)+x≤t) :
    stop a t x=true ↔ x=site m := by
  rw [stop,hold (forwardPulse e x) _ l,fence]

theorem fromRight (e : final a (2^(m+1))) (l : 2^(m+1)+2*site m≤T)
    (u : x≤site m) (z : Nat → Nat → α) :
    pull (stop a) z (fun _ _ q => q) (T-x) x=z (T-site m) (site m) := by
  have y (i : Nat) (h : i≤site m) := endGate (x:=i) (t:=T-i) e (by omega)
  have k := Nat.two_pow_pos (m+1)
  have v := across (fun i => pull (stop a) z (fun _ _ q => q) (T-i) i) u
    (fun i _ h => by
      have r : stop a (T-i) i≠true := mt (y _ (by omega)).mp (by omega)
      have b : T-i=T-(i+1)+1 := by omega
      rw [b] at r
      dsimp only
      rw [b,pull,if_neg r])
  dsimp only at v
  have b : T-site m=T-site m-1+1 := by omega
  have r := (y _ (Nat.le_refl _)).mpr rfl
  rw [b] at r
  rw [←v,b,pull,if_pos r]

theorem reflected (e : final a (2^(m+1))) (h : final g s) (u : 2^(m+1)≤s)
    (l : x≤site m) : final (fun t => west a g t x) (s+2*site m-x) := by
  intro t b
  have r := fromRight (T:=t+x) e (by omega) l (east g)
  rw [Nat.add_sub_cancel] at r
  have q := (forwardPulse h (site m)) (t+x-site m) (by omega)
  dsimp only at q ⊢
  rw [west,r,q]
  omega

theorem returnPulse (e : final a (2^(m+1))) (h : final g s) (u : 2^(m+1)≤s) :
    final (returnAt a g) (s+2*site m) := reflected e h u (Nat.zero_le _)

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
