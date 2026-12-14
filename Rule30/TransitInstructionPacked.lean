import Rule30.TransitInstructionCheck

/-!
Soundness of the packed program check. Each successful lane supplies
an actual 22-cell cone covering the two data bits and two instructions.
-/
namespace Rule30.Transit.Instruction.Packed
open Sync (wall width)
open Plan.Packed (ones ones_bit)
open Ruler

def Copy (w i : Nat) (x : Row) (j : Int) (n : Nat) :=
  ∀ k<n, w.testBit (i+k) = x (j+k)

variable {w i n t : Nat} {x : Row} {j : Int} {v : Block} {f g : Op}

private theorem tick (x : Row) (j : Int) :
    frame x 1 j=localRule (x j) (x (j+1)) (x (j+2)) := by
  simp [frame,run,step,Int.add_assoc]

theorem Copy.after (h : Copy w i x j (n+2*t)) :
    Copy (rows w t) i (frame x t) j n := by
  induction t generalizing n with
  | zero => simpa [rows,origin] using h
  | succ t ih =>
    rw [show n+2*(t+1)=n+2+2*t by omega] at h
    have q := ih h
    intro k lt
    rw [rows,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      show 1+(i+k)=i+(k+1) by omega,show 2+(i+k)=i+(k+2) by omega,
      q _ (by omega),q _ (by omega),q _ (by omega),add,tick,localRule]
    congr 3 <;> omega

def Planes.lane (p : Planes) (i : Nat) : Op :=
  ⟨p.a.testBit i,p.b.testBit i,p.c.testBit i⟩

theorem Copy.command (h : Copy w i x j (2+2*t)) (lt : i<width) :
    (commands w t).lane i = decode x j t := by
  induction t with
  | zero => simp [commands,Planes.lane,decode]
  | succ t ih =>
    have prev : Copy w i x j (2+2*t) := fun k u => h k (by omega)
    have spot : Copy w i x j (4+2*t) := fun k u => h k (by omega)
    have y : (rows w t >>> 2).testBit i=frame x t (j+2) := by
      rw [Nat.testBit_shiftRight,Nat.add_comm]
      exact spot.after 2 (by decide)
    have z : (rows w t >>> 3).testBit i=frame x t (j+3) := by
      rw [Nat.testBit_shiftRight,Nat.add_comm]
      exact spot.after 3 (by decide)
    rw [commands,decode,← ih prev]
    simp only [Planes.lane,Nat.testBit_xor,Nat.testBit_or,y,z,Op.extend,ones_bit,
      decide_eq_true lt]
    simp

private theorem select_bit {b : Bool} (u : i<width) (hit : (select w b).testBit i=true) :
    w.testBit i=b := by
  cases b <;> simpa [select,Nat.testBit_xor,u] using hit

private theorem accept_bit {p : Planes} (u : i<width) (hit : (accept p f).testBit i=true) :
    p.lane i=f := by
  simp only [accept,Nat.testBit_and,Bool.and_eq_true] at hit
  rw [Planes.lane,select_bit u hit.1.1,select_bit u hit.1.2,select_bit u hit.2]

theorem realize (hit : (window w v f g).testBit i=true) :
    i+22≤width ∧ ∀ {x : Row} {j : Int}, Copy w i x j 22 → Pair x j 5 v f g := by
  simp only [window,Nat.testBit_and,Bool.and_eq_true,ones_bit,decide_eq_true_eq] at hit
  have a := hit.1.1.1.1
  have u : i<width := by omega
  refine ⟨by omega,fun {x j} h => ?_⟩
  have q : Copy w i x j (2+2*5) := fun k l => h k (by omega)
  have z : Copy (rows w 5) i (frame x 5) j (2+2*5) := Copy.after h
  refine ⟨?_,(q.command u).symm.trans (accept_bit u hit.1.2),
    (z.command u).symm.trans (accept_bit u hit.2)⟩
  have y := select_bit u hit.1.1.1.2
  have b := select_bit u hit.1.1.2
  rw [Nat.testBit_shiftRight,Nat.add_comm,h 1 (by decide)] at y
  have aa : x (j+1)=v.a := y
  have bb : x j=v.b := by simpa using (h 0 (by decide)).symm.trans b
  rw [read,aa,bb]

end Rule30.Transit.Instruction.Packed
