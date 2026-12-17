import Rule30.TrackLyricWestProbeTapsConsole

/-! The finite drive is initialized at a tagged input. After that
it receives only port pulses. No address, target bit or age is an
input to its local update. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track.Shape (table)
set_option Elab.async false
set_option maxHeartbeats 1650000
set_option maxRecDepth 1550

abbrev Hand := Nat → Pair
def pilot (c : Hand) : Signal := fun t => (c t).1
def readingAt (p : CTS.Program) (c : Hand) (g : Signal) (t : Nat) :=
  check (cache p (pilot c) g) t 0
def counting (p : CTS.Program) (c : Hand) (g : Signal) : Nat → Fin (limit p+1)
  | 0 => ⟨0,Nat.succ_pos _⟩
  | t+1 => if stage c t=.active then bump (counting p c g t) (readingAt p c g t)
    else ⟨0,Nat.succ_pos _⟩
def pulse (p : CTS.Program) (c : Hand) (g : Signal) (t : Nat) (last : Bool) :=
  stage c t == .active && readingAt p c g t &&
    decide ((counting p c g t).val=(ordinal (tail p (pilot c) g t) last).val)

variable {p : CTS.Program} {P w v : Word} {c : Hand} {g : Signal}
  {a : Bool} {k t m : Nat}

theorem initialized (p : CTS.Program) (g : Signal)
    (h : ∀u,stage c u=.active ↔ 4*2^(m+1)≤u) (u : Nat) :
    counting p c g (4*2^(m+1)+u)=meter (limit p) (readings (cache p (pilot c) g) m) u := by
  induction u with
  | zero =>
    have r := Nat.two_pow_pos (m+1)
    rw [Nat.add_zero (4*2^(m+1))]
    generalize e : 4*2^(m+1)=n at h ⊢
    cases n with
    | zero => omega
    | succ j => rw [counting,if_neg (mt (h _).mp (by omega))];rfl
  | succ u ih =>
    rw [←Nat.add_assoc,counting,if_pos ((h _).mpr (Nat.le_add_right ..)),ih,meter]
    rfl

theorem runAt (o : opening (table P) w k t) (i : 0<k) (l : large (table P) w k)
    (e : line (table P) w k=a::v) (last : Bool) (u : Nat)
    (f : final (pilot c) (epoch (table P) w.length k))
    (d : final g (ageAt (table P) w k t))
    (h : ∀r,stage c r=.active ↔ 4*epoch (table P) w.length k≤r) :
    let p := table P
    let A := epoch p w.length k
    pulse p c g (4*A+u) last=true ↔
      date p w k t+4*A+u=target p w (k+1) (t+period p*Queue.cost p (3*k) a v) last := by
  obtain ⟨x,y⟩ := travelBound o i l
  have r := (h _).mpr (Nat.le_add_right _ u)
  rw [←cycleLength] at f h
  have b : 2^(levelAt (table P) w.length k+1)≤ageAt (table P) w k t :=
    by rw [cycleLength];omega
  let z := visit o i l e
  have q := tailAt f d b z (Nat.le_trans (Nat.le_of_lt y) (Nat.le_add_right _ u))
  have expected := promised o i l e last u (storedAt f d b z)
  dsimp only at expected ⊢
  rw [pulse,r,q]
  simp only [beq_self_eq_true,Bool.true_and]
  rw [←cycleLength,initialized _ _ h u]
  rw [←cycleLength] at expected
  exact expected

theorem overdue (o : opening (table P) w k t) (i : 0<k)
    (last : Bool) (u : Nat) :
    let p := table P
    date p w k t+4*epoch p w.length k < target p w (k+1) u last := by
  have l := ampleTime P w.length k
  have b := Sync.early o i
  have n := Nat.two_pow_pos (depth (table P) w.length k)
  rw [span _ _ (k+1),span] at l
  rw [span] at b
  dsimp only [target,interval,date]
  rw [span,span]
  split <;> omega

theorem timing (o : opening (table P) w k t) (i : 0<k) (l : large (table P) w k)
    (e : line (table P) w k=a::v)
    (f : final (pilot c) (epoch (table P) w.length k))
    (d : final g (ageAt (table P) w k t))
    (h : ∀r,stage c r=.active ↔ 4*epoch (table P) w.length k≤r)
    (last : Bool) (u : Nat) :
    let p := table P
    pulse p c g u last=true ↔
      date p w k t+u=target p w (k+1) (t+period p*Queue.cost p (3*k) a v) last := by
  by_cases j : 4*epoch (table P) w.length k≤u
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le j
    dsimp only
    rw [←Nat.add_assoc]
    exact runAt o i l e last r f d h
  have g := overdue o i last (t+period (table P)*Queue.cost (table P) (3*k) a v)
  dsimp only at g ⊢
  rw [pulse,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,h]
  exact iff_of_false (fun b => j b.1.1) (by omega)

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
