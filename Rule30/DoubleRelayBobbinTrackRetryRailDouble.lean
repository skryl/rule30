import Rule30.DoubleRelayBobbinTrackRetryRailSwitch

/-! Exactly two reads per command from the first, even when the
initial width is unknown. Shift each candidate time by whole tap
periods or by an odd half-period, whose effect is just inversion.
If the half-period would cross the second decision phase, the
first signal already resolves the generated high. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Rail.Double
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column)
open Sparse (State Credit specialize)
set_option Elab.async false

abbrev Plan := Nat → Channel → Nat
def simple : Plan := fun _ _ => 0

def turns (f : Credit) : Channel → Nat
  | .head => f.extension/2
  | _ => if f.extension%4=0 then f.extension/4 else 0

def sign (f : Credit) (c : Channel) := decide (turns f c%2=1)

def interpret (f : Credit) (u : Bool × Bool) :=
  decode (u.1 ^^ sign f .head) (u.2 ^^ sign f .late)

def Even : State → Prop
  | .before f => 2∣f.extension
  | .after _ => True

variable (p : CTS.Program) (s : Plan)
local notation "Q" => Queue.panel p
local notation "D" => Queue.Diagonal.date p

def Valid := ∀n, Fits p (3*n) (s n)

theorem available : Valid p simple := fun _ _ => Nat.zero_le _

def start (n : Nat) (c : Channel) : State → Nat
  | .before f => f.base+(Q).P*(2^(index (3*n) c)*turns f c)
  | .after z => z.nominal

def time (n : Nat) (z : State) (c : Channel) :=
  whenAt p (index (3*n) c) (s n c) (start p n c z+(Q).P*due (3*n) c)

def measure (C : Column) (n : Nat) (z : State) :=
  (C (time p s n z .head),C (time p s n z .late))

def finish (n : Nat) (u : Bool × Bool) (z : Reader.Cursor) : Option Bool × State :=
  let b := decode u.1 u.2
  (b, .after (Reader.move Q (Reader.register p) (3*n) z b))

def step (n : Nat) (u : Bool × Bool) : State → Option Bool × State
  | .before f =>
    match interpret f u with
    | some b => (some b,.before (Sparse.charge p (3*n) f b))
    | none => finish p n u (specialize p n f)
  | .after z => finish p n u z

def reg (C : Column) : Nat → State
  | 0 => Sparse.zero
  | n+1 => let z := reg C n; (step p n (measure p s C n z) z).2

def answer (C : Column) (n : Nat) :=
  let z := reg p s C n
  (step p n (measure p s C n z) z).1

theorem bounds (v : Valid p s) (n : Nat) (z : State) :
    block p (D (3*n+1))≤time p s n z .head ∧
    time p s n z .head<time p s n z .late ∧ time p s n z .late<endAt p n :=
  ⟨(calendar p (v n .head) _).1,
    next_tap p (v n .head) (j:=3*n+2) (by simp [index]) _ _ _,
    (calendar p (v n .late) _).2.1⟩

theorem chronology (v : Valid p s) (n : Nat) (z y : State) :
    time p s n z .head<time p s n z .late ∧
      time p s n z .late<time p s (n+1) y .head :=
  ⟨(bounds p s v n z).2.1,Nat.lt_of_lt_of_le (bounds p s v n z).2.2
    (Nat.le_trans (disjoint p n) (bounds p s v _ y).1)⟩

theorem shift_head (n : Nat) (f : Credit) (h : 2∣f.extension) :
    start p n .head (.before f)=(specialize p n f).nominal := by
  simp only [start,index,turns,specialize,Nat.pow_succ, Nat.mul_assoc,Nat.mul_div_cancel' h]

theorem shift_late (n : Nat) (f : Credit) (h : f.extension%4=0) :
    start p n .late (.before f)=(specialize p n f).nominal := by
  have m : 4∣f.extension := Nat.dvd_of_mod_eq_zero h
  simp only [start,index,turns,h,if_true,specialize,Nat.pow_add,show (2:Nat)^2=4 by rfl,
    Nat.mul_assoc,Nat.mul_div_cancel' m]

theorem odd_late {f : Credit} {u : Bool × Bool} (h : 2∣f.extension)
    (b : f.extension%4≠0) (a : interpret f u=none) : u.1=false := by
  have e : sign f .head=true := by
    rw [sign,turns]
    exact decide_eq_true (by omega)
  rw [interpret,e,decode] at a
  cases z : u.1
  · rfl
  simp [z] at a

theorem extension_even (f : Credit) (j : Nat) (b : Bool) (h : 2∣f.extension) :
    2∣(Sparse.charge p j f b).extension := by
  have v : 2∣Reader.payload (Reader.register p) j (some b) := by cases b <;> simp [Reader.payload,Nat.dvd_mul_right]
  exact Nat.dvd_add h (Nat.dvd_mul_left_of_dvd v _)

end Rule30.DoubleRelay.Bobbin.Track.Retry.Rail.Double
