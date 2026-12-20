import Rule30.HiddenFollowUnary

/-!
A stream of independent unary opcodes on the period-34 field.
The 3789-cell instruction plate and the following 1194-cell read
have the same total width and phase shift for every opcode.
-/
namespace Rule30.HiddenFollow.Phase.Unary
open HiddenTile
open Ruler (frame)

def Panel (x : Row) (j : Int) (p : Nat) (a : Op) :=
  Strip x (j-3789) 3789 (body a p)

def Read (x : Row) (j : Int) (p : Nat) :=
  Strip x (j-1194) 1194 (Phase.body true p)

def Slot (x : Row) (j : Int) (p : Nat) (a : Op) :=
  Panel x j p a ∧ Read x (j-3789) (p+19)

abbrev Program := Nat → Op
def tail (v : Program) : Program := fun n => v (n+1)
def Tape (x : Row) (j : Int) (p : Nat) (v : Program) :=
  ∀ n : Nat, Slot x (j-4983*↑n) (p+32*n) (v n)

set_option maxRecDepth 8192
set_option exponentiation.threshold 3900

set_option maxHeartbeats 20000000 in
theorem cycle (a : Op) : ∀ p : Fin 34,
    body a p.val<2^3789 ∧ eff (body a p.val)=pair (p.val+19) ∧
    ∀ q : Fin 4, eff q.val=pair p.val →
      tick (2^3789*q.val+body a p.val)%2^3789=body a (p.val+1) := by
  cases a <;> decide +kernel

theorem parts (a : Op) (p : Nat) :
    body a p<2^3789 ∧ eff (body a p)=pair (p+19) ∧
    ∀ q : Fin 4, eff q.val=pair p →
      tick (2^3789*q.val+body a p)%2^3789=body a (p+1) := by
  have e := cycle a ⟨p%34,by omega⟩
  dsimp only [body,pair] at e ⊢
  rw [Nat.mod_mod,show (p%34+19)%34=(p+19)%34 by omega,
    show (p%34+1)%34=(p+1)%34 by omega] at e
  exact e

variable {x : Row} {j : Int} {p q t : Nat} {a : Op} {v : Program}

theorem Panel.west (h : Panel x j p a) : Border x (j-3789) (p+19) :=
  ⟨body a p,fun i l => h i (by omega),(parts a p).2.1⟩

theorem Panel.next (h : Panel (frame x t) j p a) (e : Border (frame x t) j p) :
    Panel (frame x (t+1)) j (p+1) a := by
  obtain ⟨q,u,z⟩ := e.small
  have w := Pace.join h u (parts a p).1
  exact w.next.trim (by decide) ((parts a p).2.2 q z)

theorem Read.west (h : Read x j p) : Border x (j-1194) (p+13) :=
  exposed (b:=true) h

theorem Read.next (h : Read (frame x t) j p) (e : Border (frame x t) j p) :
    Read (frame x (t+1)) j (p+1) := by
  have u : Cold (frame x t) j p [true] := by rw [Cold];exact ⟨h,trivial⟩
  have z := u.advance e
  rw [Cold] at z
  exact z.1

theorem Slot.west (h : Slot x j p a) : Border x (j-4983) (p+32) := by
  have y := h.2.west
  rwa [show j-3789-1194=j-4983 by omega] at y

theorem Slot.next (h : Slot (frame x t) j p a) (e : Border (frame x t) j p) :
    Slot (frame x (t+1)) j (p+1) a :=
  ⟨h.1.next e,by rw [show p+1+19=p+19+1 by omega];exact h.2.next h.1.west⟩

theorem Tape.head (h : Tape x j p v) : Slot x j p (v 0) := by
  simpa using h 0

theorem Tape.rest (h : Tape x j p v) : Tape x (j-4983) (p+32) (tail v) := by
  intro n
  rw [tail,show j-4983-4983*↑n=j-4983*↑(n+1:Nat) by omega,
    show p+32+32*n=p+32*(n+1) by omega]
  exact h (n+1)

theorem Tape.rephase (h : Tape x j p v) (l : p%34=q%34) : Tape x j q v := by
  intro n
  have z := h n
  rw [Slot,Panel,Read,body,Phase.body] at z ⊢
  rwa [show (p+32*n)%34=(q+32*n)%34 by omega,
    show (p+32*n+19)%34=(q+32*n+19)%34 by omega] at z

theorem Tape.advance (h : Tape (frame x t) j p v) (e : Border (frame x t) j p) :
    Tape (frame x (t+1)) j (p+1) v := by
  intro n
  rw [show p+1+32*n=p+32*n+1 by omega]
  apply (h n).next
  cases n with
  | zero => simpa
  | succ n =>
    have z := (h n).west
    rwa [show j-4983*↑n-4983=j-4983*↑(n+1:Nat) by omega,
      show p+32*n+32=p+32*(n+1) by omega] at z

theorem Tape.wait (h : Tape x j p v) (e : ∀ i<t, Border (frame x i) j (p+i)) :
    Tape (frame x t) j (p+t) v := by
  induction t with
  | zero => rw [Ruler.origin];exact h
  | succ t ih => exact (ih (fun i l => e i (by omega))).advance (e t (by omega))

end Rule30.HiddenFollow.Phase.Unary
