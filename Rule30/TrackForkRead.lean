import Rule30.TrackForkArray

/-! Both pairs of eight-bit data banks are always measured. The Y
banks reuse one physical four-bit spacer per slot. All-zero banks
are dropped. The reader receives no phase, pop count or live list. -/
namespace Rule30.TrackFork
open TrackBrake
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open TrackKiln (X Y)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def program (p : Bool) : Word := if p then [true,true] else [true]
def expansion (p a : Bool) := Track.emit (program p) a
def long (p a : Bool) := Track.Shape.long (expansion p a)
def out (p a : Bool) := Weave.input (expansion p a)

def pack (s : List Pins) : Word :=
  let h := (s.drop 2).take 8
  let y := s.map (·.2.2.1)
  let ext := (s.take 8).map (·.2.2.2.1)
  trim (h.map (·.2.1)) ++ trim (h.map (·.2.2.2.2)) ++
    trim (y.take 8 ++ trim ext ++ y.drop 8)

def panel (x : Row) (d t i : Nat) := (List.range 12).map fun r => observe x (point d i r) t
def piece (x : Row) (d t i : Nat) := pack (panel x d t i)
def scan (x : Row) (d n t : Nat) := fuse (piece x d t) n

theorem normal (a v u : Bool) :
    pack ((List.range 12).map fun r => single (raw a r && v) u)=
    if v then (if u then Y a else X a) else [] := by
  decide +revert +kernel

theorem writes (p a v : Bool) :
    pack ((List.range 12).map fun r => write (raw a r && v) (enable p r))=
    if v then long p a else [] := by
  decide +revert +kernel

theorem outputs (p a v q : Bool) :
    pack ((List.range 12).map fun r => result (raw a r && v) (enable p r) q)=
    if v && q then out p a else [] := by
  decide +revert +kernel

variable {d i k : Nat} {p a : Bool} {w : Word}

theorem earlier (v : w[i]?=some a) (h : k≤2*d+2) :
    piece (board p d w) d (clock k) i=
      if k≤2*depth (d+1) i+1 then (if phase k then Y a else X a) else [] := by
  have e : panel (board p d w) d (clock k) i=
      (List.range 12).map (fun r => single (pulse (raw a r) (depth (d+1) i) k) (phase k)) := by
    apply List.map_congr_left
    intro r l
    exact (slot v (List.mem_range.mp l)).early h
  rw [piece,e]
  unfold pulse
  simp only [normal,decide_eq_true_eq]

theorem append (v : w[i]?=some a) :
    piece (board p d w) d (stop d+20) i=
      if d<depth (d+1) i then long p a else [] := by
  have e : panel (board p d w) d (stop d+20) i=(List.range 12).map
      fun r => write (raw a r && decide (d<depth (d+1) i)) (enable p r) := by
    apply List.map_congr_left
    intro r l
    exact (slot v (List.mem_range.mp l)).final.1
  simp only [piece,e,writes,decide_eq_true_eq]

theorem readback (v : w[i]?=some a) :
    piece (board p d w) d (stop d+40) i=
      if d<depth (d+1) i ∧ gate d i=true then out p a else [] := by
  have e : panel (board p d w) d (stop d+40) i=(List.range 12).map
      fun r => result (raw a r && decide (d<depth (d+1) i)) (enable p r) (gate d i) := by
    apply List.map_congr_left
    intro r l
    exact (slot v (List.mem_range.mp l)).final.2
  simp only [piece,e,outputs,Bool.and_eq_true,decide_eq_true_eq]

theorem first (p : Bool) (d k : Nat) (w : Word) (h : k≤d+1) :
    scan (board p d w) d w.length (clock (2*k))=Weave.input (thin w k) := by
  apply collect _ _ _ (d+1) k h
  intro i a e
  rw [earlier e (by omega),show phase (2*k)=false by simp [phase]]
  by_cases u : k≤depth (d+1) i
  · rw [if_pos (by omega),if_pos u];rfl
  rw [if_neg (by omega),if_neg u]

theorem second (p : Bool) (d k : Nat) (w : Word) (h : k≤d) :
    scan (board p d w) d w.length (clock (2*k+1))=TrackKiln.ledger (thin w k) := by
  apply collect _ _ _ (d+1) k (by omega)
  intro i a e
  rw [earlier e (by omega),show phase (2*k+1)=true by simp [phase]]
  by_cases u : k≤depth (d+1) i
  · rw [if_pos (by omega),if_pos u];rfl
  rw [if_neg (by omega),if_neg u]

theorem third (p : Bool) (d : Nat) (w : Word) :
    scan (board p d w) d w.length (stop d+20)=(thin w (d+1)).flatMap (long p) := by
  apply collect _ _ _ (d+1) (d+1) (Nat.le_refl _)
  intro i a e
  exact append e

end Rule30.TrackFork
