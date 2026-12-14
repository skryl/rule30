import Rule30.WatchDepth

/-!
A running counter with a variable length word. The phase at the
wall is fixed once and for all. There is no extra command track.
Each step costs four ticks. On an odd word the counter attempts to
decrement. On an even word it may increase by zero to three.
-/
namespace Rule30.Watched.Control.Edge

abbrev Machine := Nat × Nat

def valid (p : Machine) : Prop := p.2%128≠50
def raw (p : Machine) := packed p.1 p.2
def seed (p : Machine) := state 0 (raw p)
def stop (p : Machine) : Prop := p.1=0 ∧ p.2.testBit 0=true

instance (p : Machine) : Decidable (stop p) := by unfold stop;infer_instance

def advance (p : Machine) : Machine :=
  if p.2.testBit 0 then (p.1-1,pass (block p.2))
  else
    let z := pass p.2
    (p.1+rises z,z >>> (7*rises z))

variable {p : Machine}

theorem canonical (h : valid p) : split (raw p)=p := unique _ h _

theorem closed (h : valid p) : valid (advance p) := by
  unfold valid advance
  cases e : p.2.testBit 0 with
  | true =>
    have m := marker p.2
    rw [e] at m
    change pass (block p.2)%128=90 at m
    change pass (block p.2)%128≠50
    omega
  | false => exact leftOver (bound h e)

theorem word_step (h : ¬ stop p) : raw (advance p)=pass (raw p) := by
  unfold raw advance
  cases e : p.2.testBit 0 with
  | true =>
    have n : 0<p.1 := Nat.pos_of_ne_zero fun h0 => h ⟨h0,e⟩
    change packed (p.1-1) (pass (block p.2))=pass (packed p.1 p.2)
    conv => rhs;rw [show p.1=p.1-1+1 by omega,add_depth]
    exact (carry (blank _) _).symm
  | false =>
    let z := pass p.2
    change packed (p.1+rises z) (z >>> (7*rises z))=pass (packed p.1 p.2)
    rw [add_depth,stretch,carry e]

theorem bit (p : Machine) : (raw p).testBit 0=true ↔ stop p := by
  rcases p with ⟨n,x⟩
  cases n <;> simp [raw,packed,block,stop] <;> omega

theorem gate (p : Machine) : alarm.fires (seed p) ↔ stop p := by
  rw [seed,alarm_iff,Watched.center,Watched.edge,bit]
  exact and_iff_right rfl

theorem step (h : ¬ stop p) : Gap (seed p) 4 (seed (advance p)) := by
  have a : (raw p).testBit 0=false := by simpa using mt (bit p).mp h
  have e : seed p=row (raw p >>> 1) := by rw [row,Store.low a];rfl
  rw [e,seed,word_step h]
  refine ⟨?_,quiet _⟩
  rw [output,Watched.pass,Store.low a]
  rfl

def sim : Simulation advance stop alarm where
  Rel p x := x=seed p
  finish := by rintro p x rfl h;exact ⟨0,(gate _).mpr h⟩
  advance := by
    rintro p x rfl h
    exact ⟨4,by decide,(step h).eq,(step h).silent⟩

theorem correct (p : Machine) :
    alarm.eventually (seed p) ↔ Halts advance stop p :=
  (sim.correct (show sim.Rel p (seed p) from rfl)).symm

theorem all_words (x : Nat) :
    alarm.eventually (state 0 x) ↔ Halts advance stop (split x) := by
  have h := correct (split x)
  rw [seed,raw,pack_split] at h
  exact h

end Rule30.Watched.Control.Edge
