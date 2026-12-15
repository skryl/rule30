import Rule30.CompassLedgerPacket

/-!
Strobe indices are coordinates in this proof. Later we derive
each packet from the cells in three consecutive rows. The receiver
never gets either coordinate or a previous packet.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ledger
open CTS (Program)
open Queue (panel)
open Caliper (ray)

def gap (p : Program) (s : Nat) := (-2-ray p s).toNat

variable {p : Program} {s t u n : Nat} {a b c : State p}

def advance (t : Nat) (a : State p) := feed (gap p t) (t/8) a

def walk (s : Nat) (a : State p) : Nat → State p
  | 0 => a
  | n+1 => advance (s+n+1) (walk s a n)

def Route (s : Nat) (a : State p) (t : Nat) (b : State p) :=
  ∃ n, s+n=t ∧ walk s a n=b

def Accept (s : Nat) (a : State p) := ∃ n z, walk s a n=state .alarm z

theorem walk_add (s : Nat) (a : State p) (n m : Nat) :
    walk s a (n+m)=walk (s+n) (walk s a n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ,walk,ih,walk,Nat.add_assoc s n m]

theorem Route.refl (s : Nat) (a : State p) : Route s a s a := ⟨0,rfl,rfl⟩

theorem Route.one (s : Nat) (a : State p) :
    Route s a (s+1) (advance (s+1) a) := ⟨1,rfl,rfl⟩

theorem Route.trans (h : Route s a t b) (k : Route t b u c) : Route s a u c := by
  obtain ⟨m,rfl,rfl⟩ := h
  obtain ⟨n,rfl,rfl⟩ := k
  exact ⟨m+n,(Nat.add_assoc ..).symm,walk_add ..⟩

theorem Route.le (h : Route s a t b) : s≤t := by
  obtain ⟨n,rfl,_⟩ := h
  omega

theorem Route.future (h : Route s a t b) (k : Accept t b) : Accept s a := by
  obtain ⟨m,rfl,rfl⟩ := h
  obtain ⟨n,z,g⟩ := k
  exact ⟨m+n,z,by rw [walk_add,g]⟩

theorem persist (m : Mode p) (z : List Bool) (e : m=.stop ∨ m=.alarm)
    (s n : Nat) : walk s (state m z) n=state m z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,ih,advance,frozen _ _ _ _ e]

theorem Route.later (h : Route s a t b) (g : s<t) (e : b.mode≠.alarm)
    {z : List Bool} (f : walk s a n=state .alarm z) :
    ∃ k<n, walk t b k=state .alarm z := by
  obtain ⟨m,rfl,rfl⟩ := h
  by_cases l : m≤n
  · refine ⟨n-m,by omega,?_⟩
    rw [←walk_add,Nat.add_sub_of_le l,f]
  rw [show m=n+(m-n) by omega,walk_add,f,persist _ _ (.inr rfl)] at e
  exact False.elim (e rfl)

end Rule30.Rotor.Front.Pair.Compass.Ledger
