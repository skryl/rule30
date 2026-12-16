import Rule30.TrackDuetPropagate

namespace Rule30.TrackDuet
open ForwardLoom.B75.Meter
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
set_option Elab.async false
set_option maxHeartbeats 450000

def ray (f : Film) (E T n : Nat) :=
  f (base f T+n) (site f E T+↑n)

def read (f : Film) (E T s : Nat) :=
  f (s+offset f T) (site f E T+↑(s-3*T:Nat)) == f (base f T) (site f E T)

variable {x : Row} {D : Dates} {E T : Nat} (h : Schedule D)
    (g : Ready x (slot 0)) (l : Tail x E)
    (p : 8*blockTime≤T) (z : blockTime∣T) (w : Band D T)

include h g l p z w in
theorem toggle (n : Nat) :
    ray (before x D) E T (n+2*T)≠ray (before x D) E T n := by
  have a := (follow h g l p z w (n+2*T)).1
  unfold shift at a
  rw [show T+offset (before x D) T+(n+2*T)=base (before x D) T+n by unfold base;omega,
    show site (before x D) E T+↑(n+2*T)-↑(2*T:Nat)=site (before x D) E T+↑n by omega] at a
  exact a

include h g l p z w in
theorem parity (m : Nat) :
    (ray (before x D) E T (2*T*m) == ray (before x D) E T 0)=decide (m%2=0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ]
    have a := toggle h g l p z w (2*T*m)
    have b : decide (m.succ%2=0)= !(decide (m%2=0)) := by
      by_cases u : m%2=0
      · simp [u,show m.succ%2≠0 by omega]
      simp [u,show m.succ%2=0 by omega]
    rw [b,←ih]
    generalize ray (before x D) E T (2*T*m+2*T)=c at *
    generalize ray (before x D) E T (2*T*m)=e at *
    cases c <;> cases e <;> cases ray (before x D) E T 0 <;> simp_all

theorem address (k : Nat) (b : Bool) (v : Word) :
    scale*launch (3*k) (b::v)=3*unit k+2*unit k*(1+b.toNat+4*body v) := by
  rw [Queue.formula,Queue.body,←Nat.mul_assoc,←unit,
      Nat.mul_comm 3,Nat.mul_comm 2 (unit _),Nat.mul_assoc (unit _) 2,←Nat.mul_add]
  congr 1;omega

include h g l in
theorem decode (k : Nat) (y : Band D (unit k)) (b : Bool) (v : Word) :
    read (before x D) E (unit k) (scale*launch (3*k) (b::v))=b := by
  let m := 1+b.toNat+4*body v
  let f := before x D
  have a := parity h g l (wide k) (aligned k) y m
  have e : decide (m%2=0)=b := by
    unfold m
    cases b <;> simp [Bool.toNat] <;> omega
  rw [e] at a
  unfold read
  rw [address,Nat.add_sub_cancel_left,
      show 3*unit k+2*unit k*(1+b.toNat+4*body v)+offset f (unit k)=
        base f (unit k)+2*unit k*m by unfold base m;omega]
  simpa only [ray,Int.natCast_zero,Int.add_zero,Nat.add_zero] using a

end Rule30.TrackDuet
