import Rule30.Quad.Compact

/-!
Exact packed evolution of a finite-support right half-row, with the
left boundary supplied by the verified stationary controller.
-/
namespace Rule30.Quad.Compact
open Packet Plan.Packed
open Center (driven driven_bit)
open Motion (Left)
open ReturnMemory (Out outgoing departing)
open Center.Masks (full)

def Suffix (x : Row) (j : Int) (a : Nat) := ∀ i : Nat, a.testBit i=x (j+i)

variable {x : Row} {j : Int} {a n c t u : Nat} {v : Preload.Bits} {b : Bool}

theorem Suffix.cut (h : Suffix x j a) (n : Nat) : Has x j n a :=
  fun i _ => h i

theorem Suffix.shift (h : Suffix x j a) : Suffix x (j+1) (a >>> 1) := by
  intro i
  rw [Nat.testBit_shiftRight,h]
  congr 1
  omega

theorem Suffix.prepend (h : Suffix x (j+n) a) (z : Has x j n u) :
    Suffix x j (join 1 n u a) :=
  fun i => z.append (h.cut (i+1)) i (by omega)

theorem Suffix.after (h : Suffix x j a) (t : Nat) : Suffix (run x t) (j+t) (evolve a t) :=
  fun i => (h.cut (i+1+2*t)).after t (m:=i+1) (Nat.le_refl _) i (by omega)

theorem Suffix.pulse (h : Suffix x (j+1) a) :
    Suffix (step x) (j+1) (driven a (x j)) := by
  intro i
  rw [driven_bit,h i,h (i+1),step,show j+1+↑(i+1)=j+1+↑i+1 by omega]
  by_cases e : i=0
  · subst i; simp
  rw [if_neg e,h,show j+1+↑(i-1)=j+1+↑i-1 by omega]

def drive (a c : Nat) : Nat → Nat
  | 0 => a
  | k+1 => driven (drive a c k) (c.testBit k)

theorem Suffix.script (h : Suffix x (j+1) a) (p : ∀ i<t, run x i j=c.testBit i) :
    Suffix (run x t) (j+1) (drive a c t) := by
  induction t with
  | zero => exact h
  | succ k ih =>
    have z := (ih (fun i hi => p i (by omega))).pulse
    rw [p k (by omega)] at z
    exact z

def hop (a : Nat) := drive a 509 10 >>> 1

def back (a : Nat) : Nat → Nat
  | 0 => a
  | k+1 => hop (back a k)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem ok (b : Bool) :
    outgoing b &&& Motion.scan 13 (full 13) ReturnMemory.forward = outgoing b :=
  by decide +revert +kernel

theorem Suffix.hop (h : Suffix x (j+1) a) (z : Out x j b)
    (p : Left x j (ReturnMemory.launch v)) :
    Suffix (run x 10) (j+1+1) (Compact.hop a) := by
  have control (i : Nat) (hi : i<10) : run x i j = (509:Nat).testBit i := by
    have w := Probe.trace (v:=Motion.skip v) (qs:=ReturnMemory.forward)
      p (by decide : 0<13) (Motion.restrict z (ok b)) i hi
    simpa only [ReturnMemory.forward,Motion.words,List.getElem_ofFn] using w
  exact (h.script control).shift

theorem Suffix.back (h : Suffix x (j+1) a) (z : Out x j b)
    (p : Left x j (departing v n)) (high : v 0=true) :
    Suffix (run x (10*n)) (j+↑n+1) (Compact.back a n) := by
  induction n generalizing v with
  | zero => simpa [run,Compact.back]
  | succ n ih =>
    rw [show n+1=1+n by omega,ReturnMemory.departing_add] at p
    have y := ih p (ReturnMemory.departing_head high _)
    have m := z.advance p (ReturnMemory.departing_head high _)
    rw [Nat.mul_succ,run_add,show j+↑(n+1)+1=j+↑n+1+1 by omega]
    exact y.hop m.2 m.1

end Rule30.Quad.Compact
