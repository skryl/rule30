import Rule30.TrackPairReadClock

/-! A four-state monitor with one binary input on every ordinary tick.
It never receives a phase, timestamp, or special input symbol. A
report coincides with the actual high data reading. -/
namespace Rule30.TrackPairRead.Four
set_option Elab.async false
set_option maxHeartbeats 1800000

inductive State where
  | idle | armed | hold | check
  deriving DecidableEq
open State

def next : State → Bool → State
  | idle,false => idle
  | idle,true => armed
  | armed,false => armed
  | armed,true => hold
  | hold,false => check
  | hold,true => idle
  | check,false => idle
  | check,true => armed

def seen (s : State) (b : Bool) := decide (s=check) && b

def state (s : State) (f : Nat → Bool) : Nat → State
  | 0 => s
  | t+1 => next (state s f t) (f t)

def hit (s : State) (f : Nat → Bool) (t : Nat) := seen (state s f t) (f t)
def embed (a : Bool) := if a then armed else idle

/-- In order of increasing time the three words are 001x00100,
100x10000 and 010x10000. x is an unknown raw data bit. -/
def word (m : Nat) (x : Bool) (j : Nat) :=
  if j=3 then x else
  if m=0 then decide (j=2 ∨ j=6) else
  if m=1 then decide (j=0 ∨ j=4) else decide (j=1 ∨ j=4)

def finish (m : Nat) (a b : Bool) := embed (if b then decide (m=0) else a)
def success (m : Nat) (a b : Bool) := a && b && decide (m=2)

theorem table :
    ∀m : Fin 3,∀a b : Bool,
      state (embed a) (word m.val b) 9=finish m.val a b ∧
      ∀i : Fin 9,hit (embed a) (word m.val b) i.val=true ↔
        i.val=3 ∧ success m.val a b=true := by decide +kernel

theorem padding (m : Nat) (b : Bool) (j : Nat) (l : 9≤j) : word m b j=false := by
  simp [word,show j≠3 by omega,show j≠2 by omega,show j≠6 by omega,
    show j≠4 by omega,show j≠1 by omega,show j≠0 by omega]

theorem retained (m : Nat) (v : m<3) (a b : Bool) (j : Nat) (l : 9≤j) :
    state (embed a) (word m b) j=finish m a b := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases g : j+1=9
    · rw [g]
      exact (table ⟨m,v⟩ a b).1
    have h : 9≤j := by omega
    rw [state,ih h,padding m b j h]
    unfold finish embed
    split <;> split <;> rfl

theorem classify (m : Nat) (v : m<3) (a b : Bool) (j : Nat) :
    hit (embed a) (word m b) j=true ↔ j=3 ∧ success m a b=true := by
  by_cases l : j<9
  · exact (table ⟨m,v⟩ a b).2 ⟨j,l⟩
  simp [hit,seen,padding m b j (by omega),show j≠3 by omega]

def full (P : Nat) (f : Nat → Bool) (t : Nat) := word (t/P%3) (f (t/P)) (t%P)
def stream (P : Nat) (f : Nat → Bool) (t : Nat) := full P f (t+3)

variable {P u j : Nat}

theorem locate (P u j : Nat) (l : j<P) (f : Nat → Bool) :
    full P f (P*u+j)=word (u%3) (f u) j := by
  rw [full,Nat.mul_add_div (by omega),Nat.div_eq_of_lt l,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt l]

theorem during (f : Nat → Bool) (l : j≤P) (s : State) :
    state idle (full P f) (P*u)=s →
    state idle (full P f) (P*u+j)=state s (word (u%3) (f u)) j := by
  intro g
  induction j with
  | zero => exact g
  | succ j ih =>
    rw [←Nat.add_assoc,state,ih (by omega),locate P u j (by omega),state]

theorem entry (f : Nat → Bool) (l : 9≤P) (u : Nat) :
    state idle (full P f) (P*u)=embed (Serial.armed f u) := by
  induction u with
  | zero => rw [Nat.mul_zero];rfl
  | succ u ih =>
    rw [Nat.mul_succ,during f (Nat.le_refl _) _ ih,retained _ (Nat.mod_lt _ (by decide)) _ _ _ l]
    rw [Serial.armed];rfl

theorem atSlot (f : Nat → Bool) (l : 9≤P) (v : j<P) (u : Nat) :
    hit idle (full P f) (P*u+j)=true ↔ j=3 ∧ Serial.fires f u=true := by
  rw [hit,during f (Nat.le_of_lt v) _ (entry f l u),locate P u j v f]
  exact classify _ (Nat.mod_lt _ (by decide)) _ _ _

theorem lead (f : Nat → Bool) (l : 9≤P) :
    state idle (full P f) 3=armed := by
  have a (j : Nat) (v : j<3) : full P f j=word 0 (f 0) j := by
    simpa using locate P 0 j (by omega) f
  rw [state,state,state,a 0 (by decide),a 1 (by decide),a 2 (by decide)]
  rfl

theorem synced (f : Nat → Bool) (l : 9≤P) (t : Nat) :
    state armed (stream P f) t=state idle (full P f) (t+3) := by
  induction t with
  | zero => exact (lead f l).symm
  | succ t ih =>
    rw [state,ih,show t+1+3=t+3+1 by omega]
    rfl

theorem coincidence (f : Nat → Bool) (l : 9≤P) (t : Nat) :
    hit armed (stream P f) t=true ↔ ∃u,t=P*u ∧ Serial.fires f u=true := by
  have e : hit armed (stream P f) t=hit idle (full P f) (t+3) := by
    rw [hit,synced f l];rfl
  rw [e]
  constructor
  · let u := (t+3)/P
    let j := (t+3)%P
    have d : t+3=P*u+j := (Nat.div_add_mod ..).symm
    have v : j<P := Nat.mod_lt _ (by omega)
    intro h
    rw [d] at h
    obtain ⟨b,r⟩ := (atSlot f l v u).mp h
    exact ⟨u,by omega,r⟩
  rintro ⟨u,rfl,g⟩
  exact (atSlot f l (by omega : 3<P) u).mpr ⟨rfl,g⟩

end Rule30.TrackPairRead.Four
