import Rule30.ForwardLoomBobbinCubicBank
import Rule30.CyclicScanBobbinCircuitRunout

/-! Delay any original Bobbin word. The constant suffix releases the five-valued cursor only on the last sweep. Each variable occurrence is used once. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Cubic
open HiddenTile.Ivy.Fifo (Word line table takeOne tick)
set_option maxHeartbeats 1600000
set_option Elab.async false

variable {ι : Type}

def pins (r : Digit) : List (Input ι) → Board ι
  | [] => []
  | i::is => ⟨r,i⟩::pins (r+1) is

def finish (n q : Nat) : Board ι := onWire (.bit true) ((timer n).fill (q%5))
def prepare (n : Nat) (w : List (Input ι)) := delay (n+1) (pins 0 w)++finish n w.length
def raw (σ : ι → Bool) (w : List (Input ι)) : Word := w.map (Input.read σ)
def install (σ : ι → Bool) (n : Nat) (w : List (Input ι)) := tape σ (prepare n w)

theorem marks (σ : ι → Bool) (r : Digit) (w : List (Input ι)) :
    values σ (pins r w)=(scan r (raw σ w)).ones := by
  induction w generalizing r with
  | nil => rfl
  | cons x w ih =>
    rw [pins,values,List.flatMap_cons,←values,ih,raw,raw,List.map_cons,scan]
    rfl

theorem last {k : Nat} {u v x y : Tape} (h : Runs (k+1) x u) (g : Runs k y v) :
    turns ⟨0,x++y⟩ (k+1)=pre u (send 0 v) := by
  induction k generalizing x y with
  | zero =>
    rw [Runs,Runs] at h
    rw [Runs] at g
    change send 0 (x++y)=_
    rw [send.append,h.1,h.2,g]
  | succ k ih =>
    rw [Runs] at h g
    rw [Nat.add_comm _ 1,turns.add]
    have e : turns ⟨0,x++y⟩ 1=⟨0,(send 0 x).ones++(send 0 y).ones⟩ := by
      change send 0 (x++y)=_
      rw [send.append,h.1,pre,g.1]
    rw [e]
    exact ih h.2 g.2

theorem installed (σ : ι → Bool) (n : Nat) (w : List (Input ι)) :
    let z := install σ n w
    read z (stamp z (n+1))=scan 0 (raw σ w) := by
  dsimp only
  rw [Fifo.exact,install,scanned,prepare,values.append,finish,onWire.read,Input.read,if_pos rfl]
  have t := recover σ (n+1) (pins 0 w)
  rw [marks] at t
  rw [last t (timed n (w.length%5)),pulse,advance,pre,List.append_nil]
  have h : phase (w.length%5)=(scan 0 (raw σ w)).write := by
    rw [show (0:Digit)=phase 0 from rfl,scan.write,Nat.zero_add,raw,List.length_map]
    apply Fin.ext
    change w.length%5%5=w.length%5
    omega
  rw [h]

theorem count (r : Digit) (w : List (Input ι)) : (pins r w).length=w.length := by
  induction w generalizing r with
  | nil => rfl
  | cons x w ih => rw [pins,List.length_cons,List.length_cons,ih]

theorem footprint (σ : ι → Bool) (n : Nat) (w : List (Input ι)) :
    (install σ n w).length≤5*((overhead (n+1)+1)*w.length+limit n+4) := by
  have s := size (n+1) (pins 0 w)
  rw [count] at s
  rw [install,Circuit.size,prepare,List.length_append,finish,onWire,List.length_map,length]
  have h := small n
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Cubic
