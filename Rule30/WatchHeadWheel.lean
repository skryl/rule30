import Rule30.WatchHeadSelect
import Rule30.WatchTail

/-!
A period-29 tail continues the local selector indefinitely. The
record is at j, the selector is at j+1 and alternate data at j+2.
Five ticks later the answer is the new record at j−1. There is no
constraint on any right operand at startup.
-/
namespace Rule30.HeadDispatch
open Ruler (frame add origin)
open Plan.Packed (pack pack_bit)
open Packet (Has evolve)
open Watched.Control (Rail)

def bed (i : Nat) := (175055832:Nat).testBit (i%29)
def board : Rail
  | 0 => true
  | i+1 => bed i

def Left (x : Row) (j : Int) (p : Rail) := ∀ i : Nat, x (j-1-↑i)=p i
def Ready (x : Row) (j : Int) := Left x j board

variable {x : Row} {j : Int}

theorem Ready.header (h : Ready x j) : Header x j := by
  intro i hi
  have e : ∀ k : Fin 6, (35:Nat).testBit k.val=board (5-k.val) := by decide +kernel
  rw [show j-6+↑i=j-1-↑(5-i:Nat) by omega,h]
  exact e ⟨i,hi⟩

private def cell (k u i : Nat) :=
  if i≤k+6 then board (k+6-i) else u.testBit (i-(k+7))

set_option maxHeartbeats 2000000 in
private theorem cycle_table : ∀ k : Fin 34, ∀ u : Fin 16,
    (evolve (pack (cell k.val u.val) 11) 5).testBit 0=board k.val := by
  decide +kernel

private theorem cycle_bit (k : Nat) (u : Fin 16) :
    (evolve (pack (cell k u.val) 11) 5).testBit 0=board k := by
  by_cases small : k<34
  · exact cycle_table ⟨k,small⟩ u
  let r := (k-5)%29+5
  have congruence (a b : Nat) (z : 0<a) (y : 0<b)
      (e : (a-1)%29=(b-1)%29) : board a=board b := by
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b => simpa [board,bed] using congrArg (Nat.testBit 175055832) e
  have e : pack (cell k u.val) 11=pack (cell r u.val) 11 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i<11
    · simp only [pack_bit,hi,decide_true,Bool.true_and,cell,
        if_pos (show i≤k+6 by omega),if_pos (show i≤r+6 by unfold r;omega)]
      rw [congruence (k+6-i) (r+6-i) (by omega) (by unfold r;omega) (by unfold r;omega)]
    simp [pack_bit,hi]
  rw [e,congruence k r (by omega) (by unfold r;omega) (by unfold r;omega)]
  exact cycle_table ⟨r,by unfold r;omega⟩ u

theorem Ready.next (h : Ready x j) : Ready (frame x 5) (j-6) := by
  obtain ⟨u,a⟩ := Switch.packed x j 4
  intro k
  have b : Has x (j-7-↑k) 11 (pack (cell k u.val) 11) := by
    intro i hi
    simp [pack_bit,hi,cell]
    split
    · rw [show j-7-↑k+↑i=j-1-↑(k+6-i:Nat) by omega,h]
    rw [a _ (by omega)]
    congr 1
    omega
  have w := b.after 5 (m:=1) (by decide) 0 (by decide)
  rw [cycle_bit,show j-7-↑k+↑(5:Nat)+↑(0:Nat)=j-6-1-↑k+↑(5:Nat) by omega] at w
  exact w.symm

theorem Ready.forever (h : Ready x j) (n : Nat) :
    Ready (frame x (5*n)) (j-6*↑n) := by
  induction n with
  | zero => simpa [origin]
  | succ n ih =>
    rw [Nat.mul_succ,add,show j-6*↑(n+1:Nat)=j-6*↑n-6 by omega]
    exact ih.next

/-- The result is already in place as one of the two next inputs. -/
theorem Ready.operation (h : Ready x j) (n : Nat) :
    let z := run x (5*n)
    let k := j-↑n
    run x (5*(n+1)) (k-1)=choose (z k) (z (k+1)) (z (k+2)) := by
  have a := (h.forever n).header.fire.1
  rw [←add,←Nat.mul_succ] at a
  simp only [frame,show j-6*↑n-6+↑(5*(n+1):Nat)=j-↑n-1 by omega,
    show j-6*↑n+↑(5*n:Nat)=j-↑n by omega,
    show j-6*↑n+1+↑(5*n:Nat)=j-↑n+1 by omega,
    show j-6*↑n+2+↑(5*n:Nat)=j-↑n+2 by omega] at a
  exact a

/-- Once the output reaches zero, the very next gate selects it,
writing a one irrespective of the next alternative datum. -/
theorem Ready.reuse (h : Ready x j) (n : Nat) :
    let t := 5*(n+1)
    let k := j-↑n-1
    run x t k=false → run x t (k+1)=true ∧ run x (5*(n+1+1)) (k-1)=true := by
  dsimp only
  intro z
  have a := (h.forever n).header.fire.2
  rw [←add,←Nat.mul_succ] at a
  unfold frame at a
  rw [show j-6*↑n-6+↑(5*(n+1):Nat)=j-↑n-1 by omega,
    show j-6*↑n-5+↑(5*(n+1):Nat)=j-↑n-1+1 by omega] at a
  have b := h.operation (n+1)
  dsimp only at b
  rw [show j-↑(n+1:Nat)=j-↑n-1 by omega,z,a z] at b
  exact ⟨a z,b⟩

end Rule30.HeadDispatch
