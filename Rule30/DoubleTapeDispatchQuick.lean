import Rule30.DoubleTapeDispatchLoop

/-! Faster filling under arbitrary higher input. If the last
known bit is one, its OR conceals the next unknown bit. Track
that extra cell of certainty at each of the eight ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Quick
open Ruler
open Rule30.Plan.Packed (ones_bit)
set_option Elab.async false

def trim (z n : Nat) := n-(if z.testBit (n-1) then 1 else 2)

def clear (z n : Nat) : Nat → Nat
  | 0 => n
  | t+1 => clear (E z) (trim z n) t

def span (q p : Bool) (n : Nat) := min 305 (clear (4882 ||| (packet q p <<< 16)) (16+n) 8)

def grow (q p : Bool) (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => grow q (!p) (span q p n) k

def crossing (q : Bool) := if q then 78 else 66

variable {x : Row} {j : Int} {n z : Nat} {q p : Bool}

theorem reveal (f : Fits x j n z) (t : Nat) :
    Fits (frame x t) j (clear z n t) (evolve z t) := by
  induction t generalizing x z n with
  | zero => rw [clear,evolve,Ruler.origin];exact f
  | succ t ih =>
    rw [clear,evolve,Nat.add_comm,Ruler.add]
    apply ih
    intro i hi
    rw [tick,E_bit,show j+i+1=j+↑(i+1:Nat) by omega,show j+i+2=j+↑(i+2:Nat) by omega]
    unfold trim at hi
    split at hi
    · rename_i h
      rw [f _ (by omega),f _ (by omega)]
      by_cases lo : i+2<n
      · rw [f _ lo]
      rw [show i+1=n-1 by omega,h,Bool.true_or,Bool.true_or]
    rw [f _ (by omega),f _ (by omega),f _ (by omega)]

theorem more (h : Tail x j) (f : Fits x j n (packet q p)) :
    Fits (frame x 8) (j-16) (span q p n) (packet q (!p)) := by
  have head : Fits x (j-16) 16 4882 := h.head.1
  have g : Fits x (j-16+↑(16:Nat)) n (packet q p) := by
    rwa [show j-16+↑(16:Nat)=j by omega]
  have r := reveal (head.join g (by decide)) 8
  intro i hi
  unfold span at hi
  rw [←(pattern q p).2.2.1,Nat.testBit_and,ones_bit,decide_eq_true (by omega : i<305),
    Bool.and_true]
  exact r i (by omega)

theorem reach (h : Tail x j) (f : Fits x j n (packet q p)) (k : Nat) :
    ∃ a, Fits (frame x (8*k)) (edge j k) (grow q p n k) (packet q a) := by
  induction k generalizing x j p n with
  | zero =>
    rw [grow,Nat.mul_zero,Ruler.origin,show edge j 0=j by unfold edge;omega]
    exact ⟨p,f⟩
  | succ k ih =>
    rw [grow,show 8*(k+1)=8+8*k by omega,Ruler.add,
      show edge j (k+1)=edge (j-16) k by unfold edge;omega]
    exact ih h.next (more h f)

set_option maxRecDepth 8000 in
private theorem before (q : Bool) : grow q false 1 (crossing q)=pivot q := by
  decide +revert +kernel

private theorem past (q p : Bool) : grow q p (pivot q+1) (83-crossing q)=305 := by
  decide +revert +kernel

theorem fill (h : Tail x j) : ∃ p, Fits (frame x (8*83)) (edge j 83) 305 (packet (x j) p) := by
  have a : Fits x j 1 (packet (x j) false) := by
    intro i hi
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero,(pattern (x j) false).1]
  obtain ⟨p,f⟩ := reach h a (crossing (x j))
  rw [before] at f
  obtain ⟨r,m⟩ := choose f
  obtain ⟨u,g⟩ := reach (h.shift (crossing (x j))).1 m (83-crossing (x j))
  have l : crossing (x j)≤83 := by unfold crossing;split <;> omega
  rw [past,←Ruler.add,show 8*crossing (x j)+8*(83-crossing (x j))=8*83 by omega,
    show edge (j-16*↑(crossing (x j))) (83-crossing (x j))=edge j 83 by unfold edge;omega] at g
  exact ⟨u,g⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Quick
