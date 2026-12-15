import Rule30.TwoSixValveNativeGate

/-!
All coordinates here are in the laboratory frame. The gate
runs on the original unmodified row. The separately stated
experiment changes a single intermediate site for six ticks
of continued Rule 30 evolution.
-/
namespace Rule30.Two.Six.Valve.Native
open Ruler (frame)

def source (x y : Nat) := Loader.encoder.row (payload x y)

def choice (r : Row) (t : Nat) := run r (t+3) (↑t-5)
def amend (r : Row) (t : Nat) (b : Bool) := force (run r (t+3)) (↑t-5) b
def probe (r : Row) (t : Nat) (b : Bool) := run (amend r t b) 6 t

structure Trace (r : Row) (t x y : Nat) : Prop where
  first : run r t (↑t-2)=decide (x=0)
  empty : run r (t+2) (↑t-6)=decide (y=0)
  active : choice r t=decide (0<y)
  early : run r (t+4) (↑t-6)=(decide (x=0) && decide (y=0))
  joint : run r (t+9) t=(decide (x=0) && decide (y=0))
  gate : ∀ b, probe r t b=(decide (x=0) && !b)

private theorem shifted (r : Row) (u : Int) (t : Nat) (j : Int) :
    run (fun k => r (k+u)) t j=run r t (j+u) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,
      show j-1+u=j+u-1 by omega,show j+1+u=j+u+1 by omega]

theorem one (r : Row) (t : Nat) (i : Int) :
    amend r t true i≠amend r t false i ↔ i=↑t-5 := by
  by_cases b : i=↑t-5 <;> simp [amend,force,b]

theorem trace {r : Row} {t x y : Nat} (h : Signal (frame r t) x y) :
    Trace r t x y := by
  have j := h.joint
  obtain ⟨a,b,c,d,e⟩ := h
  rw [←Ruler.add] at b c d j
  unfold frame at a b c d j
  rw [show -2+(t:Int)=t-2 by omega] at a
  rw [show -8+↑(t+2:Nat)=(t:Int)-6 by omega] at b
  rw [show -8+↑(t+3:Nat)=(t:Int)-5 by omega] at c
  rw [show -10+↑(t+4:Nat)=(t:Int)-6 by omega] at d
  rw [show -9+↑(t+9:Nat)=(t:Int) by omega] at j
  refine ⟨a,b,c,d,j,?_⟩
  intro v
  have f : force (frame r (t+3)) (-8) v=
      fun k => amend r t v (k+↑(t+3:Nat)) := by
    funext k
    simp only [force,amend,frame,show k+↑(t+3:Nat)=↑t-5 ↔ k= -8 by omega]
  have g := e v
  rw [←Ruler.add,f,frame,shifted,show -9+↑(6:Nat)+↑(t+3:Nat)=(t:Int) by omega] at g
  exact g

theorem Trace.sensitive {r : Row} {t x y : Nat} (h : Trace r t x y) :
    probe r t true≠probe r t false ↔ x=0 := by
  rw [h.gate,h.gate]
  simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem again (d : Digit) : Packet.evolve (word d) 1024=word d := by decide +revert +kernel

variable {x y : Nat} {u : Track.Machine 0}

theorem recur (r : Track.Reach (board x y) program (state x y) 0 u) (k : Nat) :
    Trace (source x y) (u.port.now+1024*k) x y := by
  apply trace
  apply signal
  rw [source,Loader.physical]
  induction k with
  | zero => exact loaded r
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Ruler.add]
    have e := ih.after 1024
    rw [again] at e
    exact e

theorem actual (r : Track.Reach (board x y) program (state x y) 0 u) :
    Trace (source x y) u.port.now x y := recur r 0

theorem available (x y : Nat) :
    ∃ u, Track.Reach (board x y) program (state x y) 0 u ∧
      ∀ k, Trace (source x y) (u.port.now+1024*k) x y := by
  obtain ⟨u,r⟩ := Track.runs (Loader.calibrated (payload x y))
    (Loader.headed _) program (state x y) 0
  exact ⟨u,r,recur r⟩

end Rule30.Two.Six.Valve.Native
