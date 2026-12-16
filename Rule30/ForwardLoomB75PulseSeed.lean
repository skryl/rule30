import Rule30.ForwardLoomB75PulseThree
import Rule30.WatchMachine

namespace Rule30.ForwardLoom.B75.Pulse
set_option Elab.async false

open Watched.Control (build right)

def row (n : Nat) := build (west 0) n
def emitted (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => Watched.tick (clock k) (emitted n k)
def contact (n : Nat) := bits (n.testBit 0) (n.testBit 1) (n.testBit 2) (n.testBit 3) (n.testBit 4)

theorem installed (n : Nat) : Ready (row n) ↔ admitted (contact n) := by
  have e : packet (row n)=contact n := rfl
  rw [Ready,e]
  exact and_iff_right (fun j => Watched.Control.left _ _ _)

theorem left (n j : Nat) (l : 9≤j) : row n (-↑(j+7:Nat))=row n (-↑j) := by
  rw [row,Watched.Control.left,Watched.Control.left,west,west,periodic j l]

theorem right_blank (n j : Nat) (l : n<2^j) : row n (1+↑j)=false :=
  (right _ _ _).trans (Nat.testBit_lt_two_pow l)

variable {n : Nat}

theorem clocked {x : Row} (h : Ready x) (k : Nat) : run x k 0=clock k := by
  have e := ((h.laps (k/8)).through (k%8) (by omega)).1 0
  rw [←run_add,Nat.div_add_mod,head] at e
  simpa only [Int.natCast_zero,Int.neg_zero,clock,Nat.mod_mod] using e

theorem values (h : Ready (row n)) (k i : Nat) :
    run (row n) k (1+↑i)=(emitted n k).testBit i := by
  induction k generalizing i with
  | zero => exact right (west 0) n i
  | succ k ih =>
    rw [run,step,show (1:Int)+↑i+1=1+↑(i+1:Nat) by omega,ih,ih,emitted]
    cases i with
    | zero =>
      rw [show (1:Int)+↑(0:Nat)-1=0 by decide,clocked h,Watched.tick_zero]
    | succ i =>
      rw [show (1:Int)+↑(i+1:Nat)-1=1+↑i by omega,ih,Watched.tick_next]

theorem physical (h : Ready (row n)) (k : Nat) :
    high (row n) k ↔ contact (emitted n (8*k))=19 := by
  have e : packet (run (row n) (8*k))=contact (emitted n (8*k)) := by
    rw [packet,contact]
    exact congr (congr (congr (congr (congrArg bits (values h _ 0))
      (values h _ 1)) (values h _ 2)) (values h _ 3)) (values h _ 4)
  rw [high,e]

def origin := 17391347

theorem fresh : Ready (row origin) := (installed _).mpr (by unfold admitted valid;decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem observations : ∀j : Fin 30,
    decide (contact (emitted origin (8*j.val))=19)=decide (j.val%10=0) := by
  decide +kernel

theorem thirty (j : Nat) (h : j<30) : high (row origin) j ↔ j%10=0 := by
  rw [physical fresh]
  rw [←decide_eq_true_eq (p:=contact (emitted origin (8*j))=19),←decide_eq_true_eq (p:=j%10=0),observations ⟨j,h⟩]

end Rule30.ForwardLoom.B75.Pulse
