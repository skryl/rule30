import Rule30.TransitBurstReady

/-!
Align every port value with its next rising write. Each rising write to V
is part of a physical scan of a recurring register with no bound on the
number of addresses. Timing the seed once suffices for the entire run.
-/
namespace Rule30.Transit.Burst
open Ruler (frame add origin)
open HeadContact (Train)

namespace Port
variable (p : Port)

def blank : Cache := ⟨p,true⟩
def sourceRow := clip p.addr p.blank.payload

theorem prepared : p.blank.Ready p.sourceRow := start _ _

def build (a : p.carry=true) : Train where
  seed := p.sourceRow
  site := p.head
  period := 1024
  active := by decide
  start := by
    have v := p.prepared.marker.mpr a
    have t := (HeadContact.reaches_iff v.1).mp v.2
    refine ⟨v.1,?_⟩
    intro j hj
    by_cases h : j< -↑p.addr
    · exact if_pos h
    by_cases e : j= -↑p.addr
    · rw [e]
      exact (p.prepared.memory a).1
    exact t j (by simp [blank,head];omega) hj
  ready := by
    have u := p.prepared.later 8
    rw [Cache.turn] at u
    intro j hj
    exact (p.prepared.common u j (by change j> -↑p.addr;unfold head at hj;omega)).symm

def engine := p.anchor.build p.rising

theorem continuous : p.step.engine=p.engine := by
  unfold engine
  simp only [p.keep]

theorem front : p.engine.site=p.head := by
  change p.anchor.head=p.head
  rw [head,addr,p.anchor.this p.rising];rfl

theorem cycleLength : p.engine.period=1024 := rfl

theorem strip (t : Nat) : (p.anchor.blank.after t).Ready
    (frame p.engine.seed (128*t)) := p.anchor.prepared.later t

end Port

namespace State
variable (x : State)

def time := 1024*x.high+128*(8-x.p.wait)
def seed := frame x.p.engine.seed x.time

theorem prepare : x.cache.Ready x.seed := by
  have h := (x.p.strip (8*x.high)).later (8-x.p.wait)
  rw [Cache.turns,Port.blank] at h
  simp only [Bool.true_xor] at h
  have v := x.cache.back
  rw [cache] at v
  rw [v,← add,← Nat.mul_assoc] at h
  exact h

theorem literal : read x.seed=x.p ∧ highBit x.seed=odd x.high :=
  ⟨x.prepare.live.observed,x.prepare.first⟩

theorem written : data (frame x.seed 2) (!x.p.s)=x.p.step :=
  x.prepare.live.result

theorem finite {j : Int} (out : j< -2*↑x.time ∨ width≤j) : x.seed j=false := by
  rcases out with l|h
  · have a := (x.p.engine.start.after x.time).2
    rw [Port.front,Port.head] at a
    have b : x.p.addr≤3 := by unfold Port.addr;split <;> decide
    exact a _ (by omega)
  apply Suffix.bounded x.prepare.live _ h
  rw [Nat.add_zero]
  exact x.p.small

theorem tick : x.time+128=x.step.time := by
  have h := x.p.time
  have a := x.p.early
  have b := x.p.step.early
  unfold time step
  simp only
  omega

theorem execute : frame x.seed 128=x.step.seed := by
  rw [seed,← add,x.tick,seed]
  change frame x.p.engine.seed x.step.time=frame x.p.step.engine.seed x.step.time
  rw [Port.continuous]

theorem reload : read (frame x.seed 128)=data (frame x.seed 2) (!x.p.s) := by
  rw [execute,x.step.literal.1,x.written];rfl

theorem trajectory (n : Nat) : frame x.seed (128*n)=(x.iter n).seed := by
  induction n with
  | zero => rw [Nat.mul_zero,origin];rfl
  | succ n ih => rw [Nat.mul_succ,add,ih,execute,iter]

theorem laps (n : Nat) : frame x.seed (1024*n)=(State.mk x.p (x.high+n)).seed := by
  induction n with
  | zero => rw [Nat.mul_zero,origin];rfl
  | succ n ih =>
    rw [Nat.mul_succ,add,ih,show 1024=128*8 by decide,trajectory,turn,Nat.add_assoc]

theorem launch : frame x.seed (128*x.p.wait)=x.p.engine.install x.high := by
  have e : x.time+(128*x.p.wait)=1024*(x.high+1) := by
    have := x.p.early
    unfold time
    omega
  rw [seed,← add,e,Train.install,Train.phase,Port.cycleLength]

theorem carried (a : x.p.carry=true) : x.seed=x.p.engine.install x.high := by
  simpa only [x.p.now.mpr a,Nat.mul_zero,origin] using x.launch

end State

def decode (x : Row) (m : Nat) : State :=
  let p := read x
  ⟨p,p.engine.valueAt (frame x (128*p.wait)) m⟩

theorem current (x : State) (m : Nat) : decode x.seed m=⟨x.p,x.high%2^m⟩ := by
  simp only [decode,x.literal.1,x.launch,Train.installed]

theorem unique (x y : State) (u : x.seed=y.seed) : x=y := by
  have h := congrArg (fun z => decode z (x.high+y.high)) u
  have q : x.high+y.high<2^(x.high+y.high) := Nat.lt_two_pow_self
  simpa only [current,Nat.mod_eq_of_lt (show x.high<2^(x.high+y.high) by omega),
    Nat.mod_eq_of_lt (show y.high<2^(x.high+y.high) by omega)] using h

end Rule30.Transit.Burst
