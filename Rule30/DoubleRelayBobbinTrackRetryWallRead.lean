import Rule30.DoubleRelayBobbinTrackRetryWall

/-! A hold schedules two contacts. Their offsets are known before
either is measured. The second bit determines the next hold together
with the first bit, old pending symbol and observed clock. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Wall
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column)
open Rail (unit unit_pos Seek.Memory Seek.Output)
set_option Elab.async false

variable (p : CTS.Program)
local notation "Q" => Queue.panel p

def first (u : Trigger) :=
  (Q).P*reserve p u.date+(Rail.Seek.Hold.offsets p (load p u)).1

def second (u : Trigger) :=
  first p u+unit p (load p u).rank

def accept (u : Trigger) (x y : Bool) :=
  let (o,v) := Rail.Seek.Hold.accept p (load p u) x y
  (o,move p u v)

def step (u : Trigger) (C : Column) := accept p u (C (first p u)) (C (second p u))

def trigger (now : Nat) (s : Pending) : Trigger := ⟨now/(Q).P,s⟩
def appointments (now : Nat) (s : Pending) :=
  let u := trigger p now s
  (first p u,second p u)

def decideAt (now : Nat) (s : Pending) (x y : Bool) :=
  let (o,v) := accept p (trigger p now s) x y
  (o,start p v,v.pending)

theorem resume (u : Trigger) : trigger p (start p u) u.pending=u := by
  simp only [trigger,start,Nat.mul_div_cancel_left _ (show 0<(Q).P from (Q).e.positive _)]

theorem reads (u : Trigger) (C : Column) :
    let (a,b) := appointments p (start p u) u.pending
    let (o,v) := step p u C
    decideAt p (start p u) u.pending (C a) (C b)=(o,start p v,v.pending) := by
  simp only [appointments,step,decideAt,resume]

theorem multiple (u : Trigger) : unit p ((load p u).rank+1)∣(Q).P*extent p u.date := by
  have h := rank p u
  rw [restored] at h
  unfold extent capacity
  exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ (by unfold width;omega))

theorem right_phase (u : Trigger) :
    let z := load p u
    first p u%unit p (z.rank+1)=Rail.Seek.phase p z.value z.channel%unit p (z.rank+1) := by
  have g : unit p ((load p u).rank+1)∣(Q).P*reserve p u.date := by
    rw [reserve,←Nat.mul_assoc]
    exact Nat.dvd_mul_right_of_dvd (multiple p u) _
  simp only [first,Rail.Seek.Hold.offsets]
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd g,Nat.zero_add,Nat.mod_mod,Nat.mod_mod]

theorem flight (u : Trigger) (v : Rail.Seek.Memory) :
    start p u<first p u ∧ first p u<second p u ∧ second p u<start p (move p u v) := by
  have pos : 0<(Q).P := (Q).e.positive _
  obtain ⟨r,s⟩ := interval p u.date
  have a := Nat.mul_lt_mul_of_pos_left r pos
  have b := Nat.mul_le_mul_left (Q).P s
  have c := Nat.mul_lt_mul_of_pos_left (next p u.date v.value) pos
  have e := rank p u
  rw [restored] at e
  have x : 2*unit p ((load p u).rank+1)≤(Q).P*extent p u.date := by
    unfold unit extent capacity
    rw [Nat.mul_left_comm,←Nat.pow_succ']
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_right (by decide) (by unfold width;omega)
  have y : unit p (load p u).rank≤unit p ((load p u).rank+1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have o := Nat.mod_lt (Rail.Seek.phase p (load p u).value (load p u).channel)
    (unit_pos p ((load p u).rank+1))
  have z := unit_pos p (load p u).rank
  rw [Nat.mul_add] at b
  rw [Nat.mul_add,Nat.mul_left_comm (Q).P 2] at c
  simp only [start,second,first,move,Rail.Seek.Hold.offsets]
  omega

theorem inside (u : Trigger) (C : Column) :
    start p u<first p u ∧ first p u<second p u ∧ second p u<start p (step p u C).2 := by
  exact flight p u _

end Rule30.DoubleRelay.Bobbin.Track.Retry.Wall
