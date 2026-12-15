import Rule30.HiddenTileIvyHome

/-! Every cell of the initial western program is fixed by a
finite number of commands. After any number of turns, the
packet and the whole remaining program return to their sites. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot encode older newer)
open Twig (Map Feed state fill)
open Two.Feedback.Five (Held)
open Routing.Op (LeftEq)

def build (f : Feed) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => turn (f n) (build f (n+1) k)

theorem stable (f : Feed) (n u v : Nat) (j : Int)
    (l : j<0) (a : -j≤194945*↑u) (b : -j≤194945*↑v) :
    build f n u j=build f n v j := by
  induction u generalizing n v j with
  | zero => omega
  | succ u ih =>
    cases v with
    | zero => omega
    | succ v =>
      rw [build,build]
      apply turnSame _ l
      intro k p q
      exact ih _ _ k q (by omega) (by omega)

def supply (f : Feed) (n : Nat) : Row := fun j =>
  if j<0 then build f n ((-j).toNat/194945+1) j else false

def Aligned (x : Row) (f : Feed) (n : Nat) (i : Slot) := Held x (supply f n) (encode i)

def orbit (x : Row) (k : Nat) := run x (period*k)

theorem initial (f : Feed) (n : Nat) (i : Slot) :
    Aligned (fill (supply f n) i) f n i := Twig.initial (supply f) n i

theorem installed (f : Feed) (n : Nat) : LeftEq (supply f n) (turn (f n) (supply f (n+1))) := by
  intro i hi
  rw [supply,if_pos hi,build]
  apply turnSame _ hi
  intro k l q
  rw [supply,if_pos q]
  exact stable _ _ _ _ _ q (by omega) (by omega)

variable {x : Row} {f : Feed} {n : Nat} {i : Slot}

theorem Aligned.ready (g : Aligned x f n i) : Home x i (f n) (supply f (n+1)) :=
  ⟨g.base.trans (installed f n),g.data⟩

theorem Aligned.next (g : Aligned x f n i) : Aligned (run x period) f (n+1) (f n i) :=
  g.ready.output

theorem Aligned.after (g : Aligned x f n i) (k : Nat) :
    Aligned (orbit x k) f (n+k) (state f n i k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [orbit,Nat.mul_succ,run_add,state]
    exact ih.next

theorem Aligned.returned (g : Aligned x f n i) (k : Nat) (j : Int) (l : j<0) :
    run x (194945*k) j=supply f (n+k) j := (g.after k).base _ l

theorem Aligned.stored (g : Aligned x f n i) (k : Nat) :
    run x (194945*k) 4=older (state f n i k) ∧ run x (194945*k) 7=newer (state f n i k) :=
  Willow.cells (g.after k)

end Rule30.HiddenTile.Ivy
