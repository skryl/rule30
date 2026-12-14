import Rule30.PacketTargetLast

/-!
A stream of target records is a guarded recursive definition of a
diagonal tape. Each additional record resolves 241 more digits.
-/
namespace Rule30.Diagonal.Packets.Supply
open Sections
open GrowingWord (append two three)

abbrev Program := Nat → Bool × Bool

def sendWord (p : Bool × Bool) (t : Tape) :=
  append (command (nandCode p.1)) (preload p.2 t)

def approx (p : Program) (i : Nat) : Nat → Tape
  | 0 => fun _ => zero
  | k+1 => sendWord (p i) (approx p (i+1) k)

def material (p : Program) (i : Nat) : Tape := fun j => approx p i (j+1) j

theorem preserve {n : Nat} {u v : Tape} (r : Bool × Bool) (h : Same n u v) :
    Same (241+n) (sendWord r u) (sendWord r v) := by
  have e := append_same (command (nandCode r.1)) (preload_same r.2 h)
  rw [length,show 228+(13+n)=241+n by omega] at e
  exact e

theorem converge (p : Program) (i k m : Nat) (le : k≤m) :
    Same (241*k) (approx p i k) (approx p i m) := by
  induction k generalizing i m with
  | zero => intro j lt;omega
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [approx,approx,Nat.mul_succ,Nat.add_comm]
      exact preserve _ (ih _ _ (by omega))

theorem agrees (p : Program) (i k : Nat) :
    Same (241*k) (approx p i k) (material p i) := by
  intro j hi
  have a := converge p i k (k+j+1) (by omega) j hi
  have b := converge p i (j+1) (k+j+1) (by omega) j (by omega)
  exact a.trans b.symm

theorem unfold_material (p : Program) (i : Nat) :
    material p i = sendWord (p i) (material p (i+1)) := by
  funext j
  exact preserve (p i) (agrees p (i+1) j) j (by omega)

theorem periods (p : Program) {m : Nat} (h : ∀ i, p (i+m) = p i) (i : Nat) :
    material p (i+m) = material p i := by
  have e (k j : Nat) : approx p (j+m) k = approx p j k := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih => rw [approx,approx,h,show j+m+1=j+1+m by omega,ih]
  funext j
  rw [material,material,e]

end Rule30.Diagonal.Packets.Supply
