import Rule30.CyclicScanDuetGate
import Rule30.CopperAtlasArray
import Rule30.QueueVetoStrideResult

/-! Two generated bits reach this gate one to three moving rays apart.
The eastern bit a is an incoming high. The western bit b is a blocker.
The output is active low and all sites to its west have a common drive. -/
namespace Rule30.QueueVeto.Delivery
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open HiddenTile CyclicScan

abbrev Kind := Fin 3
def gap (k : Kind) := k.val+1
def span (k : Kind) := if k.val=0 then 7 else if k.val=1 then 4 else 3
def wait (k : Kind) := if k.val=0 then 5 else 3
def base (k : Kind) := if k.val=0 then 35 else 4
def size (k : Kind) := span k+gap k
def key (k : Kind) (a b : Bool) (u : Nat) := base k+2^span k*b.toNat+
  2^size k*a.toNat+2^(size k+1)*u
def drive (k : Kind) (t : Nat) := Vote.evolve (base k) t%4
def value (a b : Bool) := !a || b

theorem limits : ∀ k : Kind,
    0<span k ∧ span k≤7 ∧ wait k≤5 ∧ 2*wait k<size k+3 := by decide

theorem pins : ∀k : Kind,∀ a b : Bool,∀ u : Fin 4,
    let q := key k a b u.val
    q.testBit (span k)=b ∧ q.testBit (size k)=a ∧
    q.testBit (size k+1)=u.val.testBit 0 ∧ q.testBit (size k+2)=u.val.testBit 1 ∧
    (∀ i : Fin (span k),q.testBit i.val=(base k).testBit i.val) ∧
    (∀ i : Fin (size k),span k<i.val → q.testBit i.val=false) := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem checked : ∀k : Kind,∀ a b : Bool,∀ u : Fin 4,
    let q := key k a b u.val
    (∀ t : Fin (wait k), Vote.evolve q t.val%4=drive k t.val) ∧
    (Vote.evolve q (wait k)).testBit 0=value a b := by decide +kernel

structure Ready (x : Row) (j : Int) (k : Kind) (a b : Bool) : Prop where
  prefixBits : Strip x j (span k) (base k)
  permit : x (j+↑(span k))=b
  pulse : x (j+↑(size k))=a
  between : ∀ i, j+↑(span k)<i → i<j+↑(size k) → x i=false

variable {x y : Row} {j : Int} {k : Kind} {a b : Bool}

theorem Ready.strip (g : Ready x j k a b) :
    Strip x j (size k+3) (key k a b (Duet.tail x (j+↑(size k))).val) := by
  intro i l
  obtain ⟨p,q,r,s,t,u⟩ := pins k a b (Duet.tail x (j+↑(size k)))
  by_cases e : i<span k
  · rw [g.prefixBits i e];exact (t ⟨i,e⟩).symm
  by_cases f : i=span k
  · rw [f,g.permit,p]
  by_cases d : i<size k
  · rw [g.between _ (by omega) (by omega)]
    exact (u ⟨i,d⟩ (by change span k<i;omega)).symm
  rcases show i=size k ∨ i=size k+1 ∨ i=size k+2 by omega with h|h|h
  · rw [h,g.pulse,q]
  · rw [h,show j+↑(size k+1:Nat)=j+↑(size k)+1 by omega,r,Duet.tail]
    dsimp only
    cases x (j+↑(size k)+1) <;> cases x (j+↑(size k)+2) <;> decide
  rw [h,show j+↑(size k+2:Nat)=j+↑(size k)+2 by omega,s,Duet.tail]
  dsimp only
  cases x (j+↑(size k)+1) <;> cases x (j+↑(size k)+2) <;> decide

theorem Ready.trace (g : Ready x j k a b) (t : Nat) :
    Strip (frame x t) j (size k+3-2*t)
      (Vote.evolve (key k a b (Duet.tail x (j+↑(size k))).val) t) := by
  induction t with
  | zero => rw [Ruler.origin];exact g.strip
  | succ t ih =>
    rw [show size k+3-2*(t+1)=size k+3-2*t-2 by omega]
    exact ih.next

theorem Ready.output (g : Ready x j k a b) :
    frame x (wait k) j=value a b := by
  have z := g.trace (wait k) 0 (by have := limits k;omega)
  rw [Int.natCast_zero,Int.add_zero] at z
  exact z.trans (checked k a b _).2

theorem Ready.control (g : Ready x j k a b) (t : Nat) (l : t<wait k) :
    Strip (frame x t) j 2 (drive k t) :=
  (g.trace t).trim (by have := limits k;omega)
    ((checked k a b _).1 ⟨t,l⟩)

end Rule30.QueueVeto.Delivery
