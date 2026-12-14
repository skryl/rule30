import Rule30.Quad.FunnelOrbit
import Rule30.Quad.ShuttleReplay

/-!
Track the complete right word, including the portion beyond
the immediate operands. Local edits also have an exact replay.
-/
namespace Rule30.Quad.Funnel
open Compact (Suffix)
open Shuttle (mark delay overwrite)
open Radial (put)

def outbound (n d a : Nat) :=
  Compact.drive (Compact.back (Flight.project a) (hops n d)) controls 37

def stored (n d a : Nat) := fold (outbound n d a)
def advance (n d a : Nat) := Shuttle.collect n (stored n d a)

def history (n d a : Nat) : Nat → Nat
  | 0 => a
  | k+1 => advance n d (history n d a k)

variable {x : Row} {j : Int} {n d a : Nat}

variable {v : Motion.Tape}

theorem viewWord (h : Motion.Left x j (load n d v)) (s : Suffix x (j+1) a) :
    Suffix (run x (Funnel.access n d)) (slot j n d+1) (outbound n d a) := by
  obtain ⟨l,r⟩ := Flight.transmit h
  have z := (Flight.project_ok h s).back (n:=hops n d) r l (high _)
  rw [←run_add,show j-14+↑(hops n d)=slot j n d by unfold hops slot mark;omega] at z
  rw [Funnel.access,run_add]
  exact z.script (Funnel.arrive (toBank h).1 (toBank h).2).2.2.2

theorem storeWord (h : Motion.Left x j (load n d v)) (s : Suffix x (j+1) a) :
    Suffix (run x (record n d)) (slot j n d) (Funnel.stored n d a) := by
  rw [record,run_add]
  exact folded (toGate h).1 (viewWord h s)

theorem transferWord (h : Motion.Left x j (load n d v)) (s : Suffix x (j+1) a) :
    Suffix (run x (period n d)) (j+↑d+1) (Funnel.advance n d a) := by
  rw [period,run_add]
  exact Shuttle.collected (toRecord h).1 (storeWord h s)

theorem Ready.view (h : Ready x j n d) (s : Suffix x (j+1) a) :
    Suffix (run x (Funnel.access n d)) (slot j n d+1) (outbound n d a) := viewWord h.start s

theorem Ready.stored (h : Ready x j n d) (s : Suffix x (j+1) a) :
    Suffix (run x (record n d)) (slot j n d) (Funnel.stored n d a) := storeWord h.start s

theorem Cleared.replay (h : Cleared x j n d) (s : Suffix x (slot j n d) a) :
    Suffix (run x (delay n)) (j+↑d+1) (Shuttle.collect n a) :=
  Shuttle.collected h s

theorem Ready.advance (h : Ready x j n d) (s : Suffix x (j+1) a) :
    Suffix (run x (period n d)) (j+↑d+1) (Funnel.advance n d a) :=
  transferWord h.start s

theorem replay (n d a k : Nat) :
    Suffix (epoch (seed n d a) n d k) (origin 0 d k+1) (history n d a k) := by
  induction k with
  | zero => simpa [epoch,origin,run,history] using initial n d a
  | succ k ih =>
    rw [history,epoch,origin,Nat.succ_mul,run_add,Nat.succ_mul,Int.natCast_add,←Int.add_assoc]
    exact ((prepared n d a).all k).advance ih

theorem Cleared.replace (h : Cleared x j n d) (s : Suffix x (slot j n d) a) (b : Bool) :
    let y := put x (slot j n d) b
    Ready (run y (delay n)) (j+↑d) n d ∧
    Suffix (run y (delay n)) (j+↑d+1) (Shuttle.collect n (overwrite a b)) := by
  have u : Cleared (put x (slot j n d) b) j n d :=
    Shuttle.edit h (by unfold slot;omega) b
  exact ⟨u.reload.1,u.replay (Shuttle.replaced s b)⟩

end Rule30.Quad.Funnel
