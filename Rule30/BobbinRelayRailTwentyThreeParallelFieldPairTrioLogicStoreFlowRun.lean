import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowSecond

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The older bit arrives from the preceding machine. The younger one is the only literal pin. Both then reappear as a joint register.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Store

namespace Flow

variable {a c : Bool}

def stage (s : Tape) := assemble prepare (assemble bury s)
def release (s : Tape) := assemble openFirst (assemble transfer s)
def layout (b : Bool) (s : Tape) := stage (block b (release s))
def setup (b : Bool) (s : Tape) := layout b (reserve 188 s)

theorem panel (a b : Bool) :
    Panel (Field.register a) (label (a,b)) (layout b) 3200 188 :=
  ((launch a).follow (buryBit a)).follow
    ((writeBit a b).follow ((readFirst a b).follow (readSecond a b)))

theorem literal (p : Prefix w n) (b c : Bool) (s : Tape) :
    steps (w (layout b s)) 2=RingScan.replace (steps (w (layout c s)) 2) (n+985) b := by
  have q : Prefix stage 958 := (append prepare).thenDo (append bury)
  exact Store.switch (p.thenDo q) b c (release s)

theorem issue {u : Trace} (g : Panel (Field.register a) u w m k)
    (hn : 2≤n) (h : Running x n i a) (d : drop x n=w s) :
    Distance x (n+m) (i+k) ∧ Mark (steps x (12*(i+k))) (n+m) u ∧ drop x (n+m)=s := by
  have e : drop (steps x (12*i)) n=w (fillTrace (stack i) s) := by
    rw [Repeat.before,show trace _ _ _=stack i from h.pulses,d,g.shift]
  obtain ⟨p,q⟩ := g.issue hn h.mark e
  have t := g.through h.pulses e
  refine ⟨?_,?_,g.after d⟩
  · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
      show trace _ _ _=_ from p,show trace _ _ _=_ from t,Nat.add_comm i,←append_train]
  rw [Nat.mul_add,steps_add]
  exact q

theorem older (hn : 2≤n) (h : Running x n i a) (d : drop x n=layout b s) :
    steps x (12*(i+94)+6) (n+1631)=a := by
  have t := ((launch a).follow (buryBit a)).follow
    ((writeBit a b).follow (readFirst a b))
  have p : Mark (steps x (12*(i+94))) (n+1631+1) (shown a b) :=
    (issue (s:=assemble transfer s) t hn h d).2.1
  rw [steps_add]
  cases a
  · exact Field.extract p 6 (q:=cold) (by cases b <;> rfl)
  · exact Field.extract p 6 (q:=hot) (by cases b <;> rfl)

theorem pair (hn : 2≤n) (h : Running x n i a) (d : drop x n=layout b s) :
    Meter.State x (n+3200) (i+188) (a,b) ∧ drop x (n+3200)=s := by
  obtain ⟨u,v,t⟩ := issue (panel a b) hn h d
  exact ⟨⟨u,v⟩,t⟩

theorem run (hn : 2≤n) (h : Running x n i a) (d : drop x n=setup b s) :
    Meter.State (steps x 2256) (n+3200) i (a,b) ∧ drop (steps x 2256) (n+3200)=s := by
  rw [setup] at d
  obtain ⟨u,t⟩ := pair hn h d
  rw [Nat.add_comm i] at u
  have q : trace (steps x 2256) (n+3200) 2256=stack 188 := u.initial.split.1
  exact ⟨u.delay,by rw [Repeat.before,q,t,reserve,Repeat.packed]⟩

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
