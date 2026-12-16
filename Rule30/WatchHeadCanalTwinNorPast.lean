import Rule30.WatchHeadCanalTwinGateRailResult

/-! Any ordinary history ending with the phase-11 half-line
protects a smaller such half-line at every earlier tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor
open Watched.Control (pairs push)
set_option Elab.async false

def prior (q : Bool × Bool) := pairs (ground 11) q

theorem synchronize (q : Bool × Bool) (i : Nat) :
    prior q (i+41)=field 10 (i+41) := by
  induction i with
  | zero =>
    rcases q with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  | succ i ih =>
    rw [Nat.succ_add,back]
    change push (ground 11 (i+41)) (prior q (i+41))=_
    rw [ih]

variable {x : Row} {b : Int} {t i n : Nat}

theorem recover (h : Lower (Rule30.step x) b 11) (i : Nat) :
    prior (x b,x (b+1)) i=(x (b-↑i),x (b-↑i+1)) := by
  induction i with
  | zero => simp [prior,pairs]
  | succ i ih =>
    change push (ground 11 i) (prior (x b,x (b+1)) i)=_
    rw [ih,←h i,Rule30.step,push,show b-↑(i+1:Nat)=b-↑i-1 by omega,
      show b-↑i-1+1=b-↑i by omega]
    generalize x (b-↑i-1)=a
    generalize x (b-↑i)=c
    generalize x (b-↑i+1)=d
    cases a <;> cases c <;> cases d <;> rfl

theorem earlier (h : Lower (Rule30.step x) b 11) : Lower x (b-41) 11 := by
  intro i
  have a := recover h (i+41)
  rw [synchronize,skew] at a
  rw [show b-41-↑i=b-↑(i+41:Nat) by omega]
  exact congrArg Prod.fst a.symm

theorem rewind (h : Lower (run x t) b 11) (u : i≤t) :
    Lower (run x i) (b-41*↑(t-i:Nat)) 11 := by
  induction t generalizing b with
  | zero => rw [show i=0 by omega];simpa using h
  | succ t ih =>
    by_cases q : i=t+1
    · subst i;simpa using h
    rw [show b-41*↑(t+1-i:Nat)=b-41-41*↑(t-i:Nat) by omega]
    exact ih (earlier h) (by omega)

def links (t n : Nat) := t+13*(n+1)
def source (t n : Nat) : Int := 41*↑(links t n)
def bound (i n : Nat) : Int := 41*↑i+533*↑(n+1:Nat)

theorem protectedPast (h : Lower (run x t) (source t n) 11) (u : i≤t) :
    Lower (run x i) (bound i n) 11 := by
  have a := rewind h u
  rw [show source t n-41*↑(t-i:Nat)=bound i n by unfold source links bound;omega] at a
  exact a

theorem priorSafe (h : Lower (run x t) (source t n) 11) (u : i≤t) :
    Lower (run x i) 0 (11+i) ∧ ¬hit (run x i) 0 := by
  have a := protectedPast h u
  let k := i+13*n+12
  have z : bound i n-41*↑(k+1:Nat)=0 := by unfold bound k;omega
  have b := TwinGate.Line.reach a (k+1)
  have e := a.far k
  rw [z] at b e
  exact ⟨b.phase (by unfold k;omega),e⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor
