import Rule30.CompassGrowthCounterRaceRelayMachine

/-!
A local observer. Two pairs of blind walkers store the debit
and credit durations. Swapping their roles is a change of finite
control. No physical walker changes position in a swap. Only the
initial drain and its credits read the two Rule 30 sites.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay
open Cancel.Feedback.Cascade.Division.Store.Sum

structure Teams where
  src : Chase.Pair
  dst : Chase.Pair
  deriving DecidableEq, Repr

inductive Act where | none | kick | send | clear | swap | grow
  deriving DecidableEq, Repr

structure Order where
  pc : Label
  act : Act
  lag : Nat
  deriving DecidableEq, Repr

def applyAct (a : Teams) : Act → Teams
  | .none => a
  | .kick => ⟨a.src,Walk.kick a.dst⟩
  | .send => ⟨Chase.launch a.src,a.dst⟩
  | .clear => ⟨Chase.clear a.src,a.dst⟩
  | .swap => ⟨a.dst,a.src⟩
  | .grow => ⟨Walk.kick a.dst,a.src⟩

def route (zero paid home : Bool) : Label → Order
  | .down => if zero then ⟨.back (.test false),.swap,1⟩ else ⟨.credit,.none,1⟩
  | .credit => if paid then ⟨.down,.kick,10⟩ else ⟨.credit,.none,1⟩
  | .back s => if home then ⟨exit s,.clear,1⟩ else ⟨.give s,.send,1⟩
  | .give s => ⟨.back (flip s),.kick,10⟩
  | .bonus d => ⟨.back (.move (!d)),.grow,11⟩
  | .stop => ⟨.stop,.none,1⟩

def issue (p : Int) (pc : Label) (a : Teams) (z : Row) :=
  route (z p) (z (p+1)) (Chase.arrived a.src) pc

def move (a : Teams) (k : Nat) : Teams :=
  ⟨Chase.runWalk a.src k,Chase.runWalk a.dst k⟩

def arrive (a : Teams) (o : Order) := move (applyAct a o.act) o.lag

structure Watch where
  pc : Label
  wait : Fin 11
  teams : Teams
  deriving DecidableEq, Repr

def pending (pc : Label) (d : Nat) (a : Teams) : Watch := ⟨pc,⟨min d 10,by omega⟩,a⟩
def mark (pc : Label) (a : Teams) := pending pc 0 a

def observe (p : Int) (w : Watch) (z : Row) :=
  if w.wait.val=0 then
    let o := issue p w.pc w.teams z
    pending o.pc (o.lag-1) (move (applyAct w.teams o.act) 1)
  else pending w.pc (w.wait.val-1) (move w.teams 1)

def watch (p : Int) : Watch → Row → Nat → Watch
  | w, _, 0 => w
  | w, z, t+1 => watch p (observe p w z) (step z) t

variable {d k : Nat} {p : Int} {pc : Label} {a : Teams} {z : Row} {o : Order}

theorem bounded (p : Int) (pc : Label) (a : Teams) (z : Row) :
    0<(issue p pc a z).lag ∧ (issue p pc a z).lag≤11 := by
  cases pc <;> simp [issue,route] <;> split <;> simp

theorem plus (p : Int) (w : Watch) (z : Row) (t u : Nat) :
    watch p w z (t+u)=watch p (watch p w z t) (run z t) u := by
  induction t generalizing w z with
  | zero => rw [Nat.zero_add,watch,run]
  | succ t ih =>
    rw [Nat.succ_add,watch,watch,ih]
    rw [show run z (t+1)=run (step z) t by rw [Nat.add_comm,run_add];rfl]

theorem one (a : Teams) (k : Nat) : move a (k+1)=move (move a 1) k := by
  rw [Nat.add_comm,move,Chase.add,Chase.add];rfl

theorem pause (p : Int) (pc : Label) (a : Teams) (z : Row) (h : d≤10) (l : k≤d) :
    watch p (pending pc d a) z k=pending pc (d-k) (move a k) := by
  induction k generalizing a d z with
  | zero => rfl
  | succ k ih =>
    rw [watch,observe,one a k,show d-(k+1)=d-1-k by omega]
    simp only [pending,Nat.min_eq_left h,if_neg (show d≠0 by omega)]
    exact ih (d:=d-1) (move a 1) (step z) (by omega) (by omega)

theorem depart (f : issue p pc a z=o) (l : 0<k) (u : k≤o.lag) :
    watch p (mark pc a) z k=pending o.pc (o.lag-k) (move (applyAct a o.act) k) := by
  have h : o.lag≤11 := by rw [←f];exact (bounded ..).2
  cases k with
  | zero => omega
  | succ k =>
    rw [watch,observe,one (applyAct a o.act) k,show o.lag-(k+1)=o.lag-1-k by omega]
    change watch _ (pending _ _ _) _ _=_
    simp only [mark,pending,f]
    exact pause (d:=o.lag-1) (k:=k) _ _ _ _ (by omega) (by omega)

theorem arrival (f : issue p pc a z=o) :
    watch p (mark pc a) z o.lag=mark o.pc (arrive a o) := by
  have h : 0<o.lag := by rw [←f];exact (bounded ..).1
  rw [depart f h (Nat.le_refl _),Nat.sub_self];rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay
