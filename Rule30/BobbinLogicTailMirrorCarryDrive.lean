import Rule30.BobbinLogicTailMirrorCarryPrefix

/-! A final command makes the computed low bit select ongoing generation
or a stable population. Every later beat runs on the output itself.
Both cases remain live. This is a growth test, not a halt test. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry
open Drift (Sends flat convert realizes)
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

def close (n : Nat) (x y w u : Tape) :=
  convert (flat (n+x.length)) (flat n++x) [] ++ w ++
    convert (flat n++y) (flat (n+x.length)) u

theorem closed {n : Nat} {x y w a b : Tape}
    (h : Sends (flat n) w (flat n) a) (k : Sends x a y b) (u : Tape) :
    turns ⟨4,close n x y w u⟩ (n+x.length)=⟨4,b++u⟩ := by
  have l := realizes (flat (n+x.length)) (flat n++x) [] (by simp [flat])
  have z : y.length=x.length := by rw [←k.1,Action.length]
  have r := realizes (flat n++y) (flat (n+x.length)) u (by simp [flat,z])
  have g := (l.join (h.thenRun k)).join r
  rw [close,Spool.held g.1]
  exact congrArg (State.mk 4) g.2

namespace Drive

def start : Tape := [4,4,3,2,1,4,2,3]++flat 13++[1,0,4]
def finish : Tape := [4,4,3,2,1,0,3]++flat 14++[1,0,4]
def fuel (b : Bool) : Tape := if b then [0] else []
def engine (n : Nat) (b : Bool) := ones n++fuel b

theorem single : Sends start [1] start [1] := by
  apply Reel.sound
  decide +kernel

theorem enable (b : Bool) :
    Sends start (marker b) finish (engine 1 b) := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem arm (r : Bank) :
    Sends start r.data finish (engine (r.units+1) r.low) := by
  simpa only [engine,ones_add,List.append_assoc] using
    (keep single r.units).join (enable r.low)

theorem beat (n : Nat) (b : Bool) :
    turns ⟨4,engine n b⟩ 3=⟨4,engine (n+b.toNat) b⟩ := by
  have g : Sends (flat 3) (fuel b) (flat 3) (engine b.toNat b) := by
    cases b <;> exact ⟨rfl,rfl⟩
  have k := (keep (saved .grow) n).join g
  change Sends (flat 3) (engine n b) (flat 3) _ at k
  rw [Spool.held k.1]
  exact congrArg (State.mk 4) (by simpa only [engine,ones_add,List.append_assoc] using k.2)

theorem forever (n : Nat) (b : Bool) (k : Nat) :
    turns ⟨4,engine n b⟩ (3*k)=⟨4,engine (n+k*b.toNat) b⟩ := by
  induction k with
  | zero => simp [turns]
  | succ k ih => rw [Nat.mul_succ,turns.add,ih,beat,Nat.succ_mul,Nat.add_assoc]

def launch (r : Bank) (t : List Op) :=
  close (elapsed t) start finish (board r t) []

def input (r : Bank) (t : List Op) := Energy.literal 4 (launch r t)

theorem generating (r : Bank) (t : List Op) (k : Nat) :
    let f := execute r t
    let x := input r t
    read x (stamp x (elapsed t+24+3*k))=
      ⟨4,engine (f.units+1+k*f.low.toNat) f.low⟩ := by
  have g := closed (complete r t) (arm (execute r t)) []
  rw [List.append_nil,show start.length=24 by rfl] at g
  dsimp only
  rw [Fifo.exact,input,Energy.install,launch,turns.add,g,forever]

end Drive
end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry
