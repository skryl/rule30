import Rule30.TrackLyricWestProbeTapsMeter

/-! The comparison epoch is selected physically. Await the
anchor from the original pilot, skip one mirror return and start
on the next. The pulse is at age four times the epoch. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
set_option Elab.async false
set_option maxHeartbeats 1550000
set_option maxRecDepth 1500

inductive Arm where
  | waiting
  | zero
  | one
  | active
  deriving DecidableEq
def trigger (c : Pair) : Arm → Arm
  | .waiting => if c.1 then .zero else .waiting
  | .zero => if c.2 then .one else .zero
  | .one => if c.2 then .active else .one
  | .active => .active
def stage (x : Nat → Pair) : Nat → Arm
  | 0 => .waiting
  | t+1 => trigger (x (t+1)) (stage x t)
def label (A t : Nat) :=
  if t<A then Arm.waiting else if t<2*A then .zero else if t<4*A then .one else .active
def hands (b : Bank) (f : Nat → Pair) (D t : Nat) : Pair :=
  let c := (run b f D (D+t) 0).now
  (c.echo .anchor,c.first.wave.1)

variable {i A D t : Nat} {x : Nat → Pair}

theorem emptyArc (i : Nat) (l : 2^i<t) (m : t<2*2^i) : ¬∃k,t=2^(k+1) := by
  rintro ⟨k,e⟩
  by_cases h : k+1≤i
  · have := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have := Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤k+1 by omega)
  rw [Nat.pow_succ' ] at this
  omega

theorem phase (e : A=2^i) (q : ∀u,(x u).1=true ↔ u=A)
    (r : ∀u,(x u).2=true ↔ ∃k,u=2^(k+1)) (t : Nat) : stage x t=label A t := by
  have h := Nat.two_pow_pos i
  induction t with
  | zero => rw [stage,label,if_pos (by omega)]
  | succ t ih =>
    rw [stage,ih,label,label]
    by_cases a : t<A
    · rw [if_pos a,trigger]
      by_cases b : t+1=A
      · rw [if_pos ((q _).mpr b),if_neg (by omega),if_pos (by omega)]
      rw [if_neg (mt (q _).mp b),if_pos (by omega)]
    rw [if_neg a,if_neg (by omega : ¬t+1<A)]
    by_cases c : t<2*A
    · rw [if_pos c,trigger]
      by_cases b : t+1=2*A
      · have k : (x (t+1)).2=true := (r _).mpr ⟨i,by rw [b,e,Nat.pow_succ']⟩
        rw [if_pos k,if_neg (by omega),if_pos (by omega)]
      have k := mt (r (t+1)).mp (emptyArc i (by omega) (by omega))
      rw [if_neg k,if_pos (by omega)]
    rw [if_neg c,if_neg (by omega : ¬t+1<2*A)]
    by_cases d : t<4*A
    · rw [if_pos d,trigger]
      have z : 2^(i+1)=2*A := by rw [Nat.pow_succ',e]
      by_cases b : t+1=4*A
      · have k : (x (t+1)).2=true :=
          (r _).mpr ⟨i+1,by rw [Nat.pow_succ',z];omega⟩
        rw [if_pos k,if_neg (by omega)]
      have k := mt (r (t+1)).mp (emptyArc (i+1) (by omega) (by omega))
      rw [if_neg k,if_pos (by omega)]
    rw [if_neg d,if_neg (by omega)];rfl

theorem arm (b : Bank) (f : Nat → Pair) (d t : Nat) :
    stage (hands b f (3*2^d)) t=.active ↔ 4*(4*2^d)≤t := by
  have p := Nat.two_pow_pos d
  have l : 0<3*2^d := by omega
  have e : 4*2^d=2^(d+2) := by rw [Nat.pow_add,Nat.mul_comm]
  have q (u : Nat) : (hands b f (3*2^d) u).1=true ↔ u=4*2^d := by
    rw [hands,portCell]
    change port .anchor f (3*2^d) (3*2^d+u)=true ↔ _
    rw [anchor];omega
  have r (u : Nat) : (hands b f (3*2^d) u).2=true ↔ ∃k,u=2^(k+1) := by
    rw [hands,portCell]
    change (drum (finish f (3*2^d)) (3*2^d+u) 0).1=true ↔ _
    rw [afterHit (inputEnd _ l),returns]
  rw [phase e q r,label]
  split
  · simp;omega
  split
  · simp;omega
  split <;> simp <;> omega

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
